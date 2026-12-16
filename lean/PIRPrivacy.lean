import Std

/-!
Perfect query privacy for the binary PIR schedule.

There are m+1 parties (Option (Fin m)).  The distinguished party 'none'
receives the last XOR share.  The coins consist of m independent n-bit
words and one independent bit per scheduled message.  Every occurrence
of a label in a table can be represented by a projection from 'Local'.
We allow the sender's label to be any deterministic function of its view.

The security statement is an explicit invertible coupling of the entire
finite coin tapes.  Uniform sampling is preserved by this bijection.  It
preserves the *joint* view of the coalition, not just each marginal.
The query schedule must be fixed before sampling the target or the coins.
-/

namespace PIRPrivacy

def bx (x y : Bool) : Bool := x != y

private theorem cancel (x y : Bool) : bx (bx x y) y = x := by
  cases x <;> cases y <;> rfl

abbrev Word (n : Nat) := Fin n → Bool
abbrev Party (m : Nat) := Option (Fin m)
abbrev Local (n : Nat) := Word n × List Bool
abbrev State (P : Type) (n : Nat) := P → Local n

variable {n m : Nat}

def wx (a b : Word n) : Word n := fun j => bx (a j) (b j)

private theorem xorMove (x y d : Word n) :
    wx (wx x d) y = wx (wx x y) d := by
  funext j
  unfold wx
  cases x j <;> cases y j <;> cases d j <;> rfl

private theorem xorAssoc (x y d : Word n) :
    wx x (wx y d) = wx (wx x y) d := by
  funext j
  unfold wx
  cases x j <;> cases y j <;> cases d j <;> rfl

private theorem xorDelta (x a b : Word n) :
    wx (wx x (wx a b)) (wx b a) = x := by
  funext j
  unfold wx
  cases x j <;> cases a j <;> cases b j <;> rfl

private theorem alignBase (a b x : Word n) :
    wx a x = wx b (wx x (wx a b)) := by
  funext j
  unfold wx
  cases x j <;> cases a j <;> cases b j <;> rfl

def sumW : (k : Nat) → (Fin k → Word n) → Word n
  | 0, _ => fun _ => false
  | k + 1, r => wx (r 0) (sumW k (fun i => r i.succ))

def bump (r : Fin m → Word n) (t : Fin m) (d : Word n) : Fin m → Word n :=
  fun i => if i = t then wx (r i) d else r i

theorem sumW_bump (r : Fin m → Word n) (t : Fin m) (d : Word n) :
    sumW m (bump r t d) = wx (sumW m r) d := by
  induction m with
  | zero => exact Fin.elim0 t
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) t
    · have tail : (fun i : Fin m => bump r 0 d i.succ) = (fun i => r i.succ) := by
        funext i
        have hn : i.succ ≠ 0 :=
          fun h => Nat.succ_ne_zero i.val (congrArg Fin.val h)
        simp [bump, hn]
      rw [sumW, tail, sumW]
      simpa [bump] using xorMove (r 0) (sumW m (fun i => r i.succ)) d
    · have tail : (fun i : Fin m => bump r j.succ d i.succ) =
            bump (fun i => r i.succ) j d := by
        funext i
        simp [bump]
      have head : bump r j.succ d 0 = r 0 := by
        have hn : (0 : Fin (m + 1)) ≠ j.succ :=
          fun h => Nat.succ_ne_zero j.val (congrArg Fin.val h.symm)
        simp [bump, hn]
      rw [sumW, tail, head, ih, sumW, xorAssoc]

def initial (a : Word n) (r : Fin m → Word n) : State (Party m) n
  | none => (wx a (sumW m r), [])
  | some j => (r j, [])

def shareSum (v : State (Party m) n) : Word n :=
  wx (v none).1 (sumW m fun i => (v (some i)).1)

theorem shareSum_initial (a : Word n) (r : Fin m → Word n) :
    shareSum (initial a r) = a := by
  change wx (wx a (sumW m r)) (sumW m r) = a
  funext j
  exact cancel _ _

/-- Replace the coins stored at the absent party, if it stores random coins. -/
def moveInitial (h : Party m) (a b : Word n) (r : Fin m → Word n) :
    Fin m → Word n :=
  match h with
  | none => r
  | some j => bump r j (wx a b)

theorem moveInitial_inverse (h : Party m) (a b : Word n) (r : Fin m → Word n) :
    moveInitial h b a (moveInitial h a b r) = r := by
  cases h with
  | none => rfl
  | some j =>
    funext i
    by_cases eq : i = j <;> simp [moveInitial, bump, eq, xorDelta]

variable {P : Type}

def Outside (h : P) (v w : State P n) : Prop := ∀ i, i ≠ h → v i = w i

theorem initial_outside (h : Party m) (a b : Word n) (r : Fin m → Word n) :
    Outside h (initial a r) (initial b (moveInitial h a b r)) := by
  intro i hi
  cases h with
  | none =>
    cases i with
    | none => exact False.elim (hi rfl)
    | some _ => rfl
  | some j =>
    cases i with
    | none =>
      change (wx a (sumW m r), ([] : List Bool)) =
        (wx b (sumW m (bump r j (wx a b))), [])
      rw [sumW_bump, alignBase a b]
    | some i =>
      have ne : i ≠ j := fun e => hi (congrArg some e)
      simp [initial, moveInitial, bump, ne]

/-- One bit of the sender-receiver mask table. The labels include old pads. -/
structure Step (P : Type) (n : Nat) where
  src : P
  dst : P
  different : src ≠ dst
  label : Local n → Bool
  coord : Fin n

def cross (e : Step P n) (v : State P n) : Bool :=
  (!(v e.dst).1 e.coord) && e.label (v e.src)

variable [DecidableEq P]

def advance (e : Step P n) (v : State P n) (p : Bool) : State P n :=
  fun i =>
    if i = e.src then ((v i).1, p :: (v i).2)
    else if i = e.dst then ((v i).1, bx p (cross e v) :: (v i).2)
    else v i

theorem advance_share (e : Step P n) (v : State P n) (p : Bool) (i : P) :
    (advance e v p i).1 = (v i).1 := by
  unfold advance
  split <;> first | rfl | split <;> rfl

/-- The pad can change only if its owner is absent from the coalition. -/
def twist (h : P) (e : Step P n) (v w : State P n) (p : Bool) : Bool :=
  if e.src = h then bx (bx p (cross e v)) (cross e w) else p

theorem twist_inverse (h : P) (e : Step P n) (v w : State P n) (p : Bool) :
    twist h e w v (twist h e v w p) = p := by
  by_cases hs : e.src = h <;> simp [twist, hs, cancel]

theorem word_agrees {h : P} (e : Step P n) {v w : State P n}
    (hv : Outside h v w) (hd : e.dst ≠ h) (p : Bool) :
    bx p (cross e v) = bx (twist h e v w p) (cross e w) := by
  by_cases hs : e.src = h
  · rw [twist, if_pos hs, cancel]
  · have hc : cross e v = cross e w := by
      unfold cross
      rw [hv e.src hs, hv e.dst hd]
    rw [twist, if_neg hs, hc]

theorem advance_outside {h : P} (e : Step P n) {v w : State P n}
    (hv : Outside h v w) (p : Bool) :
    Outside h (advance e v p) (advance e w (twist h e v w p)) := by
  intro i hi
  by_cases hs : i = e.src
  · subst i
    simp [advance, twist, hi, hv e.src hi]
  · by_cases hd : i = e.dst
    · subst i
      simp only [advance, if_neg hs, if_pos rfl, hv e.dst hi, word_agrees e hv hi p]
    · simp only [advance, if_neg hs, if_neg hd, hv i hi]

/-- The tape type contains exactly one fresh independent bit per update. -/
def Pads : List (Step P n) → Type
  | [] => Unit
  | _ :: es => Bool × Pads es

def run : (es : List (Step P n)) → State P n → Pads es → State P n
  | [], v, _ => v
  | e :: es, v, p => run es (advance e v p.1) p.2

def align (h : P) : (es : List (Step P n)) → State P n → State P n → Pads es → Pads es
  | [], _, _, _ => ()
  | e :: es, v, w, p =>
    let q := twist h e v w p.1
    (q, align h es (advance e v p.1) (advance e w q) p.2)

theorem run_share (es : List (Step P n)) (v : State P n) (p : Pads es) (i : P) :
    (run es v p i).1 = (v i).1 := by
  induction es generalizing v with
  | nil => rfl
  | cons e es ih => rw [run, ih, advance_share]

theorem align_inverse (h : P) (es : List (Step P n)) (v w : State P n) (p : Pads es) :
    align h es w v (align h es v w p) = p := by
  induction es generalizing v w with
  | nil => cases p; rfl
  | cons e es ih =>
    rcases p with ⟨p, ps⟩
    simp only [align, twist_inverse, ih]

theorem run_outside {h : P} (es : List (Step P n)) {v w : State P n}
    (hv : Outside h v w) (p : Pads es) :
    Outside h (run es v p) (run es w (align h es v w p)) := by
  induction es generalizing v w with
  | nil => exact hv
  | cons e es ih =>
    exact ih (advance_outside e hv p.1) p.2

abbrev Tape (es : List (Step (Party m) n)) := (Fin m → Word n) × Pads es

def query (es : List (Step (Party m) n)) (a : Word n) (r : Tape es) :=
  run es (initial a r.1) r.2

def transport (h : Party m) (es : List (Step (Party m) n))
    (a b : Word n) (r : Tape es) : Tape es :=
  let s := moveInitial h a b r.1
  (s, align h es (initial a r.1) (initial b s) r.2)

theorem query_shareSum (es : List (Step (Party m) n)) (a : Word n) (r : Tape es) :
    shareSum (query es a r) = a := by
  unfold query shareSum
  simp only [run_share]
  exact shareSum_initial a r.1

theorem transport_inverse (h : Party m) (es : List (Step (Party m) n))
    (a b : Word n) (r : Tape es) :
    transport h es b a (transport h es a b r) = r := by
  rcases r with ⟨r, p⟩
  simp only [transport, moveInitial_inverse, align_inverse]

theorem transport_agrees (h : Party m) (es : List (Step (Party m) n))
    (a b : Word n) (r : Tape es) :
    Outside h (query es a r) (query es b (transport h es a b r)) :=
  run_outside es (initial_outside h a b r.1) r.2

/-- Uniform-tape perfect privacy, for any coalition missing at least one party.
    All parties in the coalition are matched by a *single* tape permutation. -/
theorem full_threshold_privacy (es : List (Step (Party m) n))
    (a b : Word n) (C : Party m → Prop) (miss : ∃ h, ¬ C h) :
    ∃ f g : Tape es → Tape es,
      (∀ t, g (f t) = t) ∧ (∀ t, f (g t) = t) ∧
      ∀ t i, C i → query es a t i = query es b (f t) i := by
  obtain ⟨h, hh⟩ := miss
  refine ⟨transport h es a b, transport h es b a, transport_inverse h es a b,
      transport_inverse h es b a, ?_⟩
  intro t i hi
  exact transport_agrees h es a b t i (fun e => hh (e ▸ hi))

/-- A bijection on the support preserves exact counts under uniform sampling. -/
private theorem perm_uniform {A : Type} [DecidableEq A]
    (space : List A) (u : ∀ x y : A, space.count x = space.count y)
    (f g : A → A) (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x) :
    (space.map f).Perm space := by
  rw [List.perm_iff_count]
  intro x
  rw [← u (g x) x]
  simp only [List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro y _
  simp only [Function.comp_apply, beq_iff_eq]
  constructor
  · intro e
    rw [← e, gf]
  · intro e
    rw [e, fg]

/-- All Boolean tests of the *entire* coalition have the same frequency
on any exhaustive enumeration of tapes of equal multiplicity. -/
theorem full_threshold_counts (es : List (Step (Party m) n))
    [DecidableEq (Tape es)] (space : List (Tape es))
    (u : ∀ x y : Tape es, space.count x = space.count y)
    (a b : Word n) (C : Party m → Prop) (miss : ∃ h, ¬ C h)
    (test : ((i : Party m) → C i → Local n) → Bool) :
    space.countP (fun t => test (fun i _ => query es a t i)) =
    space.countP (fun t => test (fun i _ => query es b t i)) := by
  obtain ⟨f,g,gf,fg,agree⟩ := full_threshold_privacy es a b C miss
  have perm := perm_uniform space u f g gf fg
  rw [← perm.countP_eq (fun t => test (fun i _ => query es b t i)), List.countP_map]
  apply List.countP_congr
  intro t _
  have same : (fun i (_ : C i) => query es a t i) =
      (fun i (_ : C i) => query es b (f t) i) := by
    funext i hi
    exact agree t i hi
  simp only [Function.comp_apply, same]

/-! Public-degree contraction.  A path which has already moved to the
receiver can be padded with rounds of public degree zero. -/

def gap (K k : Nat) : Nat := if k < K then 0 else k / 48

private theorem chain (k : Nat → Nat) (dec : ∀ t, k (t+1) ≤ k t) (s t : Nat) :
    k (s+t) ≤ k s := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => exact Nat.le_trans (dec (s+t)) ih

private theorem shrink_block (K : Nat) (hK : 96 ≤ K) (k : Nat → Nat)
    (dec : ∀ t, k (t+1) + gap K (k t) ≤ k t) (s : Nat) :
    k (s+96) < K ∨ 2 * k (s+96) ≤ k s := by
  by_cases low : k (s+96) < K
  · exact Or.inl low
  right
  have mono : ∀ t, k (t+1) ≤ k t := by
    intro t
    have dt := dec t
    omega
  have bound : ∀ t ≤ 96, 96 * k (s+t) + t * k (s+96) ≤ 96 * k s := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      have h0 := ih (by omega)
      have h1 := chain k mono (s+t) (96-t)
      rw [show s + t + (96 - t) = s + 96 by omega] at h1
      have h2 := dec (s+t)
      rw [gap, if_neg (show ¬ k (s+t) < K by omega)] at h2
      rw [Nat.succ_mul t, ← Nat.add_assoc s t 1]
      omega
  have last := bound 96 (by omega)
  omega

/-- After 96r rounds every continuing residual has small public degree,
provided that its original public degree was strictly below 2^r. -/
theorem degree_after_rounds (K : Nat) (hK : 96 ≤ K) (k : Nat → Nat)
    (dec : ∀ t, k (t+1) + gap K (k t) ≤ k t) (r : Nat) (start : k 0 < 2^r) :
    k (96*r) < K := by
  have mono : ∀ t, k (t+1) ≤ k t := by
    intro t
    have dt := dec t
    omega
  have blocks : ∀ b : Nat, k (96*b) < K ∨ 2^b * k (96*b) ≤ k 0 := by
    intro b
    induction b with
    | zero => right; simp
    | succ b ih =>
      rw [Nat.mul_succ]
      rcases ih with small | before
      · exact Or.inl (Nat.lt_of_le_of_lt (chain k mono (96*b) 96) small)
      · rcases shrink_block K hK k dec (96*b) with small | step
        · exact Or.inl small
        · right
          rw [Nat.pow_succ, Nat.mul_assoc]
          exact Nat.le_trans (Nat.mul_le_mul_left _ step) before
  rcases blocks r with small | bound
  · exact small
  · by_cases stop : k (96*r) < K
    · exact stop
    have h := Nat.mul_le_mul_left (2^r) (show 1 ≤ k (96*r) by omega)
    rw [Nat.mul_one] at h
    omega

/-- Along a residual path the increases in hidden degree telescope.
Only the final transfer to the receiver can cost an additional k. -/
theorem hidden_budget (K : Nat) (k d : Nat → Nat)
    (dec : ∀ t, k (t+1) + gap K (k t) ≤ k t)
    (inc : ∀ t, d (t+1) ≤ d t + 8 * gap K (k t)) (r : Nat) :
    d r + 8 * k r ≤ d 0 + 8 * k 0 := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    have a := dec r
    have b := inc r
    omega

theorem transfer_budget (K : Nat) (k d : Nat → Nat)
    (dec : ∀ t, k (t+1) + gap K (k t) ≤ k t)
    (inc : ∀ t, d (t+1) ≤ d t + 8 * gap K (k t)) (r : Nat) :
    k r + d r + 8 * gap K (k r) ≤ d 0 + 9 * k 0 := by
  have h := hidden_budget K k d dec inc r
  have lower := dec r
  have mono : ∀ t, k (t+1) ≤ k t := by
    intro t
    have dt := dec t
    omega
  have max := chain k mono 0 r
  rw [Nat.zero_add] at max
  omega

/-!
Folding and grouping correctness.

We check the Boolean part of the local identity after projection from
the extension field, including the extra pure hidden term.  'Projected'
is the required *input* about a row polynomial after translation.  No
existence or degree theorem about row polynomials is assumed globally.
A terminal message is grouped by the server and the public monomial,
so one answer bit per public slot suffices, even for many local terms.
-/

private theorem xor4 (a b c d : Bool) :
    bx (bx a b) (bx c d) = bx (bx a c) (bx b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xorAssocBit (a b c : Bool) :
    bx a (bx b c) = bx (bx a b) c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem dist (c a b : Bool) :
    (c && bx a b) = bx (c && a) (c && b) := by
  cases c <;> cases a <;> cases b <;> rfl

private theorem false_bx (b : Bool) : bx false b = b := by cases b <;> rfl
private theorem bx_false (b : Bool) : bx b false = b := by cases b <;> rfl

/-- The complement occurs because z^(2^k-1) = 1 + u^S in the field. -/
theorem projected_step (gate hidden publicValue err : Bool)
    (h : publicValue = bx ((!gate) && hidden) err) :
    bx publicValue (bx hidden err) = (gate && hidden) := by
  rw [h]
  cases gate <;> cases hidden <;> cases err <;> rfl

abbrev Support (P : Type) (n : Nat) := List (P × Fin n)
abbrev Slot (P : Type) (n : Nat) := P × Support P n

def mon (w : P → Word n) : Support P n → Bool
  | [] => true
  | (i,j) :: t => w i j && mon w t

omit [DecidableEq P] in
private theorem mon_append (w : P → Word n) (p q : Support P n) :
    mon w (p ++ q) = (mon w p && mon w q) := by
  induction p with
  | nil => simp [mon]
  | cons x xs ih =>
    rcases x with ⟨i,j⟩
    simp only [List.cons_append, mon, ih, Bool.and_assoc]

structure Row (P : Type) (n : Nat) where
  src : P
  dst : P
  block : List (Fin n)
  hidden : Local n → Bool
  publicValue : Local n → Bool

def Row.gate (e : Row P n) (v : State P n) : Bool :=
  e.block.all ((v e.dst).1)

inductive Expr (P : Type) (n : Nat) where
  | leaf (i : P) (f : Local n → Bool)
  | add (x y : Expr P n)
  | mul (s : Support P n) (x : Expr P n)
  | lower (e : Row P n) (nonzeroTerms : Expr P n)

def original (v : State P n) : Expr P n → Bool
  | .leaf i f => f (v i)
  | .add x y => bx (original v x) (original v y)
  | .mul s x => mon (fun i => (v i).1) s && original v x
  | .lower e _ => e.gate v && e.hidden (v e.src)

/-- Input obligations for every occurrence of a homogeneous substitution. -/
def Projected (v : State P n) : Expr P n → Prop
  | .leaf _ _ => True
  | .add x y => Projected v x ∧ Projected v y
  | .mul _ x => Projected v x
  | .lower e z =>
    e.publicValue (v e.dst) = bx ((!e.gate v) && e.hidden (v e.src)) (original v z) ∧
    Projected v z

structure Atom (P : Type) (n : Nat) where
  slot : Slot P n
  f : Local n → Bool

def compile : Expr P n → List (Atom P n)
  | .leaf i f => [⟨(i, []), f⟩]
  | .add x y => compile x ++ compile y
  | .mul s x => (compile x).map fun a => ⟨(a.slot.1, s ++ a.slot.2), a.f⟩
  | .lower e z =>
    ⟨(e.dst, []), e.publicValue⟩ :: ⟨(e.src, []), e.hidden⟩ :: compile z

def parity {A : Type} (f : A → Bool) : List A → Bool
  | [] => false
  | a :: t => bx (f a) (parity f t)

private theorem parity_append {A : Type} (f : A → Bool) (l r : List A) :
    parity f (l ++ r) = bx (parity f l) (parity f r) := by
  induction l with
  | nil => simp [parity, false_bx]
  | cons a l ih => rw [List.cons_append, parity, ih, parity, xorAssocBit]

def value (v : State P n) (a : Atom P n) : Bool :=
  mon (fun i => (v i).1) a.slot.2 && a.f (v a.slot.1)

omit [DecidableEq P] in
private theorem scaled_value (v : State P n) (s : Support P n) (l : List (Atom P n)) :
    parity (value v) (l.map fun a => ⟨(a.slot.1, s ++ a.slot.2), a.f⟩) =
    (mon (fun i => (v i).1) s && parity (value v) l) := by
  induction l with
  | nil => simp [parity]
  | cons a l ih =>
    simp only [List.map_cons, parity, ih, dist, value, mon_append, Bool.and_assoc]

omit [DecidableEq P] in
/-- A sequence of local replacements expands to a sum of local atoms. -/
theorem fold_correct (v : State P n) (x : Expr P n) (ok : Projected v x) :
    parity (value v) (compile x) = original v x := by
  induction x with
  | leaf i f => simp [value, mon, parity, compile, original, bx_false]
  | add x y hx hy =>
    rw [compile, parity_append, hx ok.1, hy ok.2, original]
  | mul s x ih => rw [compile, scaled_value, ih ok, original]
  | lower e z ih =>
    rw [compile, parity, parity, ih ok.2, original]
    simpa only [value, mon, Bool.true_and] using
      projected_step _ _ _ _ ok.1

/-- Only one server's own labels are arguments to each answer bit. -/
def answer (atoms : List (Atom P n)) (slot : Slot P n) (labels : Local n) : Bool :=
  parity (fun a : Atom P n => if slot = a.slot then a.f labels else false) atoms

def decode (slots : List (Slot P n)) (w : P → Word n) (a : Slot P n → Bool) : Bool :=
  parity (fun s => mon w s.2 && a s) slots

private theorem parity_split {A : Type} (f g : A → Bool) (l : List A) :
    parity (fun x => bx (f x) (g x)) l = bx (parity f l) (parity g l) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [parity, ih, parity, parity, xor4]

private theorem parity_zero {A : Type} (l : List A) :
    parity (fun _ => false) l = false := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [parity, ih]; rfl

private theorem parity_onehot {A : Type} [DecidableEq A] (l : List A)
    (nodup : l.Nodup) (x : A) (b : Bool) :
    parity (fun y => if y = x then b else false) l =
      if x ∈ l then b else false := by
  induction l with
  | nil => simp [parity]
  | cons y l ih =>
    obtain ⟨h,rest⟩ := List.nodup_cons.mp nodup
    rw [parity, ih rest]
    by_cases eq : y = x
    · subst y
      simp [h, bx_false]
    · simp [eq, Ne.symm eq, false_bx]

theorem grouping_correct (v : State P n) (atoms : List (Atom P n))
    (slots : List (Slot P n)) (nodup : slots.Nodup)
    (covers : ∀ a ∈ atoms, a.slot ∈ slots) :
    decode slots (fun i => (v i).1) (fun s => answer atoms s (v s.1)) =
      parity (value v) atoms := by
  induction atoms with
  | nil =>
    simp only [decode, answer, parity, Bool.and_false, parity_zero]
  | cons a atoms ih =>
    have mem := covers a (by simp)
    have rest := ih (fun b hb => covers b (List.mem_cons_of_mem _ hb))
    let w := fun i => (v i).1
    have split :
        (fun s : Slot P n => mon w s.2 && answer (a :: atoms) s (v s.1)) =
        (fun s => bx (if s = a.slot then value v a else false)
                       (mon w s.2 && answer atoms s (v s.1))) := by
      funext s
      by_cases eq : s = a.slot
      · subst s
        simp [answer, parity, dist, value, w]
      · simp [answer, parity, eq, false_bx]
    unfold decode at rest ⊢
    rw [split, parity_split, parity_onehot slots nodup, if_pos mem, rest, parity]

/-- End-to-end recombination.  The row theorem is isolated in 'ok'.
    'rep' is the source expansion of the database polynomial in the shares.
    Neither assumption is a statement about the compiled answer bits. -/
theorem folded_PIR_correct (es : List (Step (Party m) n)) (a : Word n)
    (r : Tape es) (D : Word n → Bool) (f : Expr (Party m) n)
    (rep : ∀ v, original v f = D (shareSum v))
    (ok : Projected (query es a r) f)
    (slots : List (Slot (Party m) n)) (nodup : slots.Nodup)
    (covers : ∀ u ∈ compile f, u.slot ∈ slots) :
    decode slots (fun i => (initial a r.1 i).1)
      (fun s => answer (compile f) s (query es a r s.1)) = D a := by
  have same : (fun i => (query es a r i).1) = (fun i => (initial a r.1 i).1) := by
    funext i
    exact run_share es (initial a r.1) r.2 i
  rw [← same, grouping_correct _ _ slots nodup covers, fold_correct _ _ ok, rep,
      query_shareSum]


/-! Concrete query and answer communication, with explicit parameters.

For m+1 parties a decoder coefficient is a product of at most mK shares
when every processed block contributes at most K (zero-based or repeated
coordinates are allowed).  Enumerating all lists of this length or less
is enough.  Remove duplicates in the public dictionary before grouping.
-/

private def distinctEntries {A : Type} [DecidableEq A] : List A → List A
  | [] => []
  | a :: as =>
    let ys := distinctEntries as
    if a ∈ ys then ys else a :: ys

private theorem distinct_spec {A : Type} [DecidableEq A] (l : List A) :
    (distinctEntries l).Nodup ∧ (distinctEntries l).length ≤ l.length ∧
      ∀ x ∈ l, x ∈ distinctEntries l := by
  induction l with
  | nil => simp [distinctEntries]
  | cons a as ih =>
    simp only [distinctEntries, List.length_cons]
    by_cases h : a ∈ distinctEntries as
    · rw [if_pos h]
      refine ⟨ih.1, Nat.le.step ih.2.1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · exact ih.2.2 x hx
    · rw [if_neg h]
      refine ⟨List.nodup_cons.mpr ⟨h,ih.1⟩, Nat.succ_le_succ ih.2.1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.2.2 x hx)

private def grid {A B : Type} (x : List A) (y : List B) : List (A × B) :=
  x.flatMap fun a => y.map fun b => (a,b)

private theorem grid_length {A B : Type} (x : List A) (y : List B) :
    (grid x y).length = x.length * y.length := by
  induction x with
  | nil => simp [grid]
  | cons a xs ih =>
    change ((y.map fun b => (a,b)) ++ grid xs y).length = (xs.length+1)*y.length
    rw [List.length_append, List.length_map, ih, Nat.succ_mul, Nat.add_comm]

private theorem grid_mem {A B : Type} {x : List A} {y : List B}
    {a : A} {b : B} (ha : a ∈ x) (hb : b ∈ y) : (a,b) ∈ grid x y :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

private def strings {A : Type} (letters : List A) : Nat → List (List A)
  | 0 => [[]]
  | k + 1 => [] :: (grid letters (strings letters k)).map (fun p => p.1 :: p.2)

private theorem strings_length {A : Type} (letters : List A) (k : Nat) :
    (strings letters k).length ≤ (letters.length+1)^k := by
  induction k with
  | zero => simp [strings]
  | succ k ih =>
    rw [strings, List.length_cons, List.length_map, grid_length, Nat.pow_succ,
        Nat.mul_comm _ (letters.length+1), Nat.add_mul, Nat.one_mul]
    have h := Nat.mul_le_mul_left letters.length ih
    have hp : 0 < (letters.length+1)^k := Nat.pow_pos (by omega)
    omega

private theorem strings_mem {A : Type} (letters : List A) (all : ∀ a, a ∈ letters)
    (k : Nat) (w : List A) (short : w.length ≤ k) : w ∈ strings letters k := by
  induction k generalizing w with
  | zero =>
    have e : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [e,strings]
  | succ k ih =>
    cases w with
    | nil => exact List.mem_cons_self
    | cons a w =>
      have h := grid_mem (all a) (ih w (Nat.le_of_succ_le_succ short))
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a,w),h,rfl⟩)

private theorem enum_fin {k : Nat} (a : Fin k) : a ∈ List.finRange k := by
  apply List.mem_iff_getElem.mpr
  refine ⟨a.val, ?_, ?_⟩
  · simp
  · simp

private def parties (m : Nat) : List (Party m) :=
  none :: (List.finRange m).map some

private theorem parties_mem (a : Party m) : a ∈ parties m := by
  cases a with
  | none => exact List.mem_cons_self
  | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,enum_fin i,rfl⟩)

def dictionary (m n K : Nat) : List (Slot (Party m) n) :=
  distinctEntries (grid (parties m)
    (strings (grid (parties m) (List.finRange n)) (m*K)))

theorem dictionary_length (m n K : Nat) :
    (dictionary m n K).length ≤ (m+1)*((m+1)*n+1)^(m*K) := by
  unfold dictionary
  apply Nat.le_trans (distinct_spec _).2.1
  rw [grid_length]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (strings_length _ _))
  simp [grid_length,parties]

theorem dictionary_mem (K : Nat) (s : Slot (Party m) n) (short : s.2.length ≤ m*K) :
    s ∈ dictionary m n K := by
  apply (distinct_spec _).2.2
  apply grid_mem (parties_mem s.1)
  apply strings_mem _ _ _ _ short
  intro a
  exact grid_mem (parties_mem a.1) (enum_fin a.2)

/-- For fixed public slots, the same low-degree bound on every compiled
term suffices to derive reconstruction, without assuming a slot cover. -/
theorem dictionary_correct (es : List (Step (Party m) n)) (a : Word n)
    (r : Tape es) (D : Word n → Bool) (f : Expr (Party m) n)
    (rep : ∀ v, original v f = D (shareSum v))
    (ok : Projected (query es a r) f)
    (K : Nat) (low : ∀ u ∈ compile f, u.slot.2.length ≤ m*K) :
    decode (dictionary m n K) (fun i => (initial a r.1 i).1)
      (fun s => answer (compile f) s (query es a r s.1)) = D a :=
  folded_PIR_correct es a r D f rep ok _ (distinct_spec _).1
    (fun u hu => dictionary_mem K _ (low u hu))

/-- The client sends n bits per party, and each scheduled update sends
one bit to each of its two endpoints. The schedule is public. -/
def queryBits (es : List (Step (Party m) n)) : Nat := (m+1)*n + 2*es.length

/-- In one table update each old sender bit gives at most n fresh pairs. -/
inductive TableSchedule (m n : Nat) : Nat → List (Step (Party m) n) → Prop where
  | start : TableSchedule m n 0 []
  | next {r : Nat} {es batch : List (Step (Party m) n)}
      (prev : TableSchedule m n r es) (size : batch.length ≤ n * queryBits es) :
      TableSchedule m n (r+1) (es ++ batch)

theorem query_size {r : Nat} {es : List (Step (Party m) n)}
    (h : TableSchedule m n r es) :
    queryBits es ≤ ((m+1)*n)*(1+2*n)^r := by
  induction h with
  | start => simp [queryBits]
  | @next r es batch prev size ih =>
    have sum : queryBits (es ++ batch) = queryBits es + 2*batch.length := by
      simp only [queryBits, List.length_append, Nat.mul_add, Nat.add_assoc]
    rw [sum, Nat.pow_succ, ← Nat.mul_assoc]
    apply Nat.le_trans _ (Nat.mul_le_mul_right (1+2*n) ih)
    rw [Nat.mul_comm (queryBits es), Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 size) _

/-- Explicit total bit bound, summed across all parties. -/
theorem communication_bound {r : Nat} {es : List (Step (Party m) n)}
    (h : TableSchedule m n r es) (K : Nat) :
    queryBits es + (dictionary m n K).length ≤
      ((m+1)*n)*(1+2*n)^r + (m+1)*((m+1)*n+1)^(m*K) :=
  Nat.add_le_add (query_size h) (dictionary_length m n K)

private theorem growth_bound (a b r t c : Nat) (ha : a ≤ 2^(t+t))
    (hb : b ≤ 2^(t+t)) (hr : r ≤ c*t) :
    a*b^r ≤ 2^((t+t)*(c*t+1)) := by
  calc
    a*b^r ≤ (2^(t+t))*(2^(t+t))^r :=
      Nat.mul_le_mul ha (Nat.pow_le_pow_left hb r)
    _ = (2^(t+t))^(r+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ (2^(t+t))^(c*t+1) :=
      Nat.pow_le_pow_right (by exact Nat.pow_pos (by decide)) (by omega)
    _ = 2^((t+t)*(c*t+1)) := by rw [Nat.pow_mul]

/-- If t bounds both binary lengths and c*t bounds both the number of
table updates and the maximum total residual degree, this is a quadratic
exponent in t. For fixed party count, t may grow as log₂(n+2). -/
theorem communication_quasipolylog {r : Nat} {es : List (Step (Party m) n)}
    (h : TableSchedule m n r es) (K t c : Nat) (ht : 1 ≤ t)
    (hm : m+1 ≤ 2^t) (hn : n+1 ≤ 2^t) (hr : r ≤ c*t) (hK : m*K ≤ c*t) :
    queryBits es + (dictionary m n K).length ≤ 2^((t+t)*(c*t+1)+1) := by
  have hb : (m+1)*(n+1) ≤ 2^(t+t) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hm hn
  rw [Nat.mul_add, Nat.mul_one] at hb
  have hd : 1+2*n ≤ 2^(t+t) := by
    have hp : 2 ≤ 2^t := Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) ht
    have hh := Nat.mul_le_mul hp hn
    rw [← Nat.pow_add] at hh
    omega
  have a := growth_bound ((m+1)*n) (1+2*n) r t c (by omega) hd hr
  have b := growth_bound (m+1) ((m+1)*n+1) (m*K) t c (by omega) (by omega) hK
  apply Nat.le_trans (communication_bound h K)
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_le_add a b

end PIRPrivacy
