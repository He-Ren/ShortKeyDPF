import EdgeResult

/-!
A query-count model for the dealer and evaluator. A program with index d
makes exactly d adaptive calls to the long generator. We count generator
calls and row-vector lookups, leaving ordinary arithmetic, the PIR client,
and the work to compute a public vector outside this model.
-/
noncomputable section
namespace EdgeWork
open NestedDPF NestedDPF.Tree TreePRG VectorTree EdgeVector LiftPIR
variable {κ B n q : ℕ} {α β I Q J X : Type}

inductive Calls (κ B : ℕ) (α : Type) : ℕ → Type where
  | done : α → Calls κ B α 0
  | ask {n : ℕ} : Root κ → (Sample κ B → Calls κ B α n) → Calls κ B α (n+1)

def run (G : Long κ B) : {d : ℕ} → Calls κ B α d → α
  | _, .done a => a
  | _, .ask s next => run G (next (G s))

def map (f : α → β) : {d : ℕ} → Calls κ B α d → Calls κ B β d
  | _, .done a => .done (f a)
  | _, .ask s next => .ask s (fun x => map f (next x))

theorem run_map (G : Long κ B) (f : α → β) (prog : Calls κ B α n) :
    run G (map f prog) = f (run G prog) := by
  induction prog with
  | done => rfl
  | ask s next ih => exact ih (G s)

def correctBlock (l r : Block κ) (a : Bool) : Correction κ :=
  ⟨seedXor (l (!a)).seed (r (!a)).seed, fun d => ((l d).ctrl ^^ (r d).ctrl) ^^ (d == a)⟩

def stepBlock (l : Block κ) (c : Correction κ) (s : Node κ) (a : Bool) : Node κ :=
  follow (fun _ => l) c s a

/-- The same two expansions supply the corrections and next states. -/
def dealer (v : Payload B) : (xs : List Bool) → Node κ → Node κ →
    Calls κ B (CW κ B) (2*(xs.length+1))
  | [], l, r =>
    .ask l.seed fun x => .ask r.seed fun y => .done ⟨[], terminal v x.2 y.2⟩
  | a::xs, l, r =>
    .ask l.seed fun x => .ask r.seed fun y =>
      let c := correctBlock x.1 y.1 a
      map (consCW c) (dealer v xs (stepBlock x.1 c l a) (stepBlock y.1 c r a))

theorem run_dealer (G : Long κ B) (v : Payload B) (xs : List Bool) (l r : Node κ) :
    run G (dealer v xs l r) = gen G v xs l r := by
  induction xs generalizing l r with
  | nil => rfl
  | cons a xs ih =>
    simp only [dealer, run, run_map, ih, gen]
    rfl

/-- Padding on malformed inputs keeps the query count fixed. -/
def pad (x : α) : (d : ℕ) → Calls κ B α d
  | 0 => .done x
  | d+1 => .ask ⟨0, Nat.pow_pos (by decide)⟩ fun _ => pad x d

theorem run_pad (G : Long κ B) (x : α) (d : ℕ) : run G (pad x d) = x := by
  induction d <;> simp_all [pad, run]

/-- A single endpoint walk supplies all B coordinates. -/
def walk : (xs : List Bool) → List (Correction κ) →
    Payload B → Node κ → Calls κ B (Payload B) (xs.length+1)
  | [], [], w, s =>
    .ask s.seed fun x => .done (fun i => x.2 i ^^ (s.ctrl && w i))
  | a::xs, c::cs, w, s =>
    .ask s.seed fun x => walk xs cs w (stepBlock x.1 c s a)
  | [], _::_, _, _ => pad (fun _ => false) _
  | _::_, [], _, _ => pad (fun _ => false) _

theorem run_walk (G : Long κ B) (xs : List Bool) (cs : List (Correction κ))
    (w : Payload B) (s : Node κ) (i : Fin B) :
    run G (walk xs cs w s) i =
    evalPath (branch G) (fun r => (G r).2 i) ⟨cs,w i⟩ xs s := by
  induction xs generalizing cs s with
  | nil => cases cs with
    | nil => rfl
    | cons => rw [walk, run_pad]; rfl
  | cons a xs ih => cases cs with
    | nil => rw [walk, run_pad]; rfl
    | cons c cs =>
      rw [walk, run, evalPath]
      exact ih _ _

def castCost {d : ℕ} (h : n = d) (a : Calls κ B α n) : Calls κ B α d := h ▸ a
theorem run_cast {d : ℕ} (G : Long κ B) (h : n = d) (a : Calls κ B α n) :
    run G (castCost h a) = run G a := by subst d; rfl

/-! A complete endpoint traversal. Both children see the same expansion of
their parent. The index on Calls charges for both subtrees even if the
caller will inspect just one leaf of the returned table. -/

def bindCalls {m : ℕ} (f : α → Calls κ B β m) :
    {d : ℕ} → Calls κ B α d → Calls κ B β (m + d)
  | _, .done x => f x
  | _, .ask s next => .ask s (fun v => bindCalls f (next v))

theorem run_bindCalls {m : ℕ} (G : Long κ B) (f : α → Calls κ B β m)
    (p : Calls κ B α n) : run G (bindCalls f p) = run G (f (run G p)) := by
  induction p with
  | done => rfl
  | ask s next ih => exact ih (G s)

def visits : ℕ → ℕ
  | 0 => 1
  | d + 1 => visits d + visits d + 1

theorem visits_eq (q : ℕ) : visits q = 2^(q+1) - 1 := by
  have count (d : ℕ) : visits d + 1 = 2^(d+1) := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [visits, pow_succ 2 (d+1)]
      omega
  rw [← count]
  omega

abbrev LeafTable (B : ℕ) := List Bool → Payload B

def joinLeaves (left right : LeafTable B) : LeafTable B
  | [] => fun _ => false
  | a :: xs => if a then right xs else left xs

/-- Only the requested depth is inspected. As for walk, any correction
list of the wrong length gives zero and is padded to the stated cost. -/
def traverseAll : (d : ℕ) → List (Correction κ) → Payload B → Node κ →
    Calls κ B (LeafTable B) (visits d)
  | 0, [], w, s =>
    .ask s.seed fun x => .done (fun _ i => x.2 i ^^ (s.ctrl && w i))
  | d+1, c :: cs, w, s =>
    .ask s.seed fun x =>
      bindCalls (fun left : LeafTable B =>
        map (joinLeaves left) (traverseAll d cs w (stepBlock x.1 c s true)))
        (traverseAll d cs w (stepBlock x.1 c s false))
  | 0, _ :: _, _, _ => pad (fun _ _ => false) _
  | _+1, [], _, _ => pad (fun _ _ => false) _

theorem run_traverseAll (G : Long κ B) (xs : List Bool) (cs : List (Correction κ))
    (w : Payload B) (s : Node κ) :
    run G (traverseAll xs.length cs w s) xs = run G (walk xs cs w s) := by
  induction xs generalizing cs s with
  | nil =>
    cases cs with
    | nil => rfl
    | cons => simp only [List.length_nil, traverseAll, walk, run_pad]
  | cons a xs ih =>
    cases cs with
    | nil => simp only [List.length_cons, traverseAll, walk, run_pad]
    | cons c cs =>
      simp only [List.length_cons, traverseAll, run, run_bindCalls, run_map, joinLeaves, walk]
      cases a <;> exact ih _ _

abbrev Neighbor (i : I) := {j : I // j ≠ i}
abbrev DealerIndex (I : Type) := Σ i : I, Neighbor i
abbrev EvalIndex (i : I) (Q : Type) := Neighbor i × Bool × Q

variable (G : Long κ B) (c : Q ≃ Root q) (e : J ≃ Fin B)

def makePair (v : Q × (J → Bit)) (r : EdgeVector.Coins κ) :
    Calls κ B (Key κ B × Key κ B) (2*(q+1)) :=
  let w := dealer (encode e v.2) (bits (c v.1)) ⟨r.1,false⟩ ⟨r.2,true⟩
  map (fun a => ((r.1,a), (r.2,a))) (castCost (by simp) w)

def setup (msg : I × I → Q × (J → Bit)) (r : Edge.Coins I (EdgeVector.Coins κ))
    (d : DealerIndex I) : Calls κ B (Key κ B × Key κ B) (2*(q+1)) :=
  makePair c e (msg (d.1,d.2.val)) (r (d.1,d.2.val))

theorem run_setup (msg : I × I → Q × (J → Bit)) (r : Edge.Coins I (EdgeVector.Coins κ))
    (d : DealerIndex I) :
    run G (setup c e msg r d) = Edge.generate (DPF G c e) msg r (d.1,d.2.val) := by
  simp only [setup, makePair, run_map, run_cast, run_dealer]
  rfl

def endpoint (κ : ℕ) (k : Key κ B) (side : Bool) (u : Q) :
    Calls κ B (J → Bit) (q+1) :=
  map (decode e) (castCost (by simp) (walk (bits (c u)) k.2.cs k.2.w ⟨k.1,side⟩))

theorem run_endpoint (k : Key κ B) (side : Bool) (u : Q) :
    run G (endpoint c e κ k side u) =
    (if side then (DPF G c e).right else (DPF G c e).left) k u := by
  simp only [endpoint, run_map, run_cast]
  funext j
  cases side <;> simp only [DPF, Bool.false_eq_true, if_false, if_true, decode, run_walk] <;> rfl

def task (W : Edge.Weights I X Q (J → Bit) Bit) (i : I) (x : X)
    (key : Edge.Local I (Key κ B)) (d : EvalIndex i Q) : Calls κ B Bit (q+1) :=
  match key d.1.val with
  | none => pad 0 _
  | some pair =>
    let side := d.2.1
    let u := d.2.2
    let k := if side then pair.2 else pair.1
    map (fun v => W (if side then d.1.val else i) x u v) (endpoint c e κ k side u)

def fullEndpoint (κ : ℕ) (k : Key κ B) (side : Bool) :
    Calls κ B (Q → J → Bit) (visits q) :=
  map (fun tab u => decode e (tab (bits (c u)))) (traverseAll q k.2.cs k.2.w ⟨k.1,side⟩)

theorem run_fullEndpoint (k : Key κ B) (side : Bool) (u : Q) :
    run G (fullEndpoint c e κ k side) u = run G (endpoint c e κ k side u) := by
  simp only [fullEndpoint, endpoint, run_map, run_cast]
  have aux (xs : List Bool) (hlen : xs.length = q) :
      run G (traverseAll q k.2.cs k.2.w ⟨k.1,side⟩) xs =
      run G (walk xs k.2.cs k.2.w ⟨k.1,side⟩) := by
    rw [← hlen]
    exact run_traverseAll _ _ _ _ _
  rw [aux _ (by simp)]

abbrev FullIndex (i : I) := Neighbor i × Bool

variable [Fintype Q] in
def fullTask (W : Edge.Weights I X Q (J → Bit) Bit) (i : I) (x : X)
    (key : Edge.Local I (Key κ B)) (d : FullIndex i) :
    Calls κ B Bit (visits q) :=
  match key d.1.val with
  | none => pad 0 _
  | some pair =>
    let k := if d.2 then pair.2 else pair.1
    map (fun tab => ∑ u, W (if d.2 then d.1.val else i) x u (tab u))
      (fullEndpoint c e κ k d.2)

variable [Fintype Q] in
theorem run_fullTask (W : Edge.Weights I X Q (J → Bit) Bit) (i : I) (x : X)
    (key : Edge.Local I (Key κ B)) (d : FullIndex i) :
    run G (fullTask c e W i x key d) =
    ∑ u : Q, run G (task c e W i x key (d.1,d.2,u)) := by
  cases h : key d.1.val with
  | none => simp [fullTask, task, h, run_pad]
  | some pair => simp only [fullTask, task, h, run_map, run_fullEndpoint]

variable [Fintype I] [DecidableEq I] [Fintype Q]

theorem run_tasks (W : Edge.Weights I X Q (J → Bit) Bit) (i : I) (x : X)
    (key : Edge.Local I (Key κ B)) (self : key i = none) :
    (∑ d, run G (task c e W i x key d)) = Edge.eval (DPF G c e) W i x key := by
  unfold Edge.eval
  rw [← Finset.sum_erase Finset.univ (a := i) (by simp [self])]
  have mem (j : I) : j ∈ Finset.univ.erase i ↔ j ≠ i := by simp
  rw [Finset.sum_subtype _ mem, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases h : key j.val with
  | none => simp [task, h, run_pad]
  | some pair =>
    rw [add_comm]
    simp only [task, h, run_map, run_endpoint, Bool.false_eq_true, if_false, if_true,
      Edge.foldKey]

theorem serialized (W : Edge.Weights I X Q (J → Bit) Bit) (i : I) (x : X)
    (msg : I × I → Q × (J → Bit)) (r : Edge.Coins I (EdgeVector.Coins κ)) :
    let ks := Edge.generate (DPF G c e) msg r
    let l := EdgeFinal.send i ks
    (∑ d, run G (task c e W i x (EdgeWire.parse κ B q i l) d)) =
      Edge.eval (DPF G c e) W i x (Edge.distribute ks i) := by
  intro ks l
  dsimp only [ks, l]
  rw [EdgeWire.parse_send]
  exact run_tasks G c e W i x _ (by simp [Edge.distribute])

omit [Fintype Q] in
theorem neighbors (i : I) : Fintype.card (Neighbor i) = Fintype.card I - 1 := by
  rw [Fintype.card_subtype_compl (fun j => j = i), Fintype.card_subtype_eq]

omit [Fintype Q] in
theorem dealer_count (I : Type) [Fintype I] [DecidableEq I] :
    Fintype.card (DealerIndex I) = Fintype.card I * (Fintype.card I - 1) := by
  rw [Fintype.card_sigma]
  simp [neighbors]

include c

theorem local_count (i : I) :
    Fintype.card (EvalIndex i Q) = 2 * (Fintype.card I - 1) * 2^q := by
  rw [Fintype.card_prod, neighbors, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_congr c, Fintype.card_fin]
  ring

theorem local_bound (i : I) {C : ℕ} (hq : q ≤ C*n) :
    Fintype.card (EvalIndex i Q) ≤ 2 * (Fintype.card I - 1) * (2^n)^C := by
  rw [local_count c, ← pow_mul, Nat.mul_comm n C]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hq)

def depth (_ : Calls κ B α n) : ℕ := n

omit [Fintype Q] in
theorem dealer_calls (msg : I × I → Q × (J → Bit)) (r : Edge.Coins I (EdgeVector.Coins κ)) :
    ∑ d : DealerIndex I, depth (setup c e msg r d) =
      Fintype.card I * (Fintype.card I - 1) * (2*(q+1)) := by
  simp [depth, dealer_count]

theorem local_calls (W : Edge.Weights I X Q (J → Bit) Bit) (i : I) (x : X)
    (key : Edge.Local I (Key κ B)) :
    ∑ d : EvalIndex i Q, depth (task c e W i x key d) =
      2 * (Fintype.card I - 1) * 2^q * (q+1) := by
  simp [depth, local_count c]

theorem serialized_full (W : Edge.Weights I X Q (J → Bit) Bit) (i : I) (x : X)
    (msg : I × I → Q × (J → Bit)) (r : Edge.Coins I (EdgeVector.Coins κ)) :
    let ks := Edge.generate (DPF G c e) msg r
    let l := EdgeFinal.send i ks
    (∑ d, run G (fullTask c e W i x (EdgeWire.parse κ B q i l) d)) =
      Edge.eval (DPF G c e) W i x (Edge.distribute ks i) := by
  simpa only [Fintype.sum_prod_type, run_fullTask] using serialized G c e W i x msg r

theorem full_calls (W : Edge.Weights I X Q (J → Bit) Bit) (i : I) (x : X)
    (key : Edge.Local I (Key κ B)) :
    ∑ d : FullIndex i, depth (fullTask c e W i x key d) =
      2 * (Fintype.card I - 1) * (2^(q+1) - 1) := by
  simp [depth, FullIndex, Fintype.card_prod, neighbors, visits_eq, Nat.mul_comm]

end EdgeWork
