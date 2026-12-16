import EdgeVector
/-!
End-to-end loss and actual serialized length of the vector-query compiler.
The adversary can choose a pair of secrets as a function of its random
tape and use that same tape when testing the entire coalition's keys.
-/
noncomputable section
namespace EdgeFinal
open NestedDPF VectorTree EdgeVector LiftPIR
variable {κ B q : ℕ} {I Q J M T Z X K F : Type}

structure Adversary (I K M Z : Type) where
  pick : Z → Bool → M
  judge : Z → Edge.View I K → Bool

def Adversary.cast (A : Adversary I K M Z) : Edge.Attack I K M Z :=
  ⟨A.pick, fun z v => VectorSecurity.yes (A.judge z v)⟩

variable (G : Long κ B) (c : Q ≃ Root q) (e : J ≃ Fin B)
variable [DecidableEq I] [Fintype I]

theorem correctness [DecidableEq Q] [Fintype Q] [AddCommGroup F]
    {C : Edge.Client I Q (J → Bit) M T} {W : Edge.Weights I X Q (J → Bit) F}
    {goal : M → X → F} (pir : Edge.CorrectPIR C W goal) (p : Edge.Pivot I)
    (a : M) (t : T) (m : Edge.Pads I (J → Bit)) (r : Edge.Coins I (EdgeVector.Coins κ))
    (x : X) :
    let k := Edge.generate (DPF G c e) (Edge.inputs p (C.qry a t) (C.payload a t) m) r
    (∑ i, Edge.eval (DPF G c e) W i x (Edge.distribute k i)) = goal a x :=
  Edge.reconstruct (EdgeVector.correct G c e) pir p a t m r x

/-- The list of wire encodings contains every outgoing and incoming key once. -/
def send (i : I) (keys : Edge.PairKeys I (Key κ B)) : List Bool :=
  (Finset.univ.erase i).toList.flatMap fun j =>
    EdgeVector.wire (keys (i,j)).1 ++ EdgeVector.wire (keys (j,i)).2

theorem length (i : I) (msg : I × I → Q × (J → Bit))
    (r : Edge.Coins I (EdgeVector.Coins κ)) :
    (send i (Edge.generate (DPF G c e) msg r)).length =
      2 * (Fintype.card I - 1) * (κ + q*(κ+2) + B) := by
  let ks := Edge.generate (DPF G c e) msg r
  let L := κ + q*(κ+2) + B
  have left (j : I) : (EdgeVector.wire (ks (i,j)).1).length = L :=
    length_key G c e (msg (i,j)).1 (msg (i,j)).2 (r (i,j)) false
  have right (j : I) : (EdgeVector.wire (ks (j,i)).2).length = L :=
    length_key G c e (msg (j,i)).1 (msg (j,i)).2 (r (j,i)) true
  have lengths (l : List I) :
      (l.flatMap fun j => EdgeVector.wire (ks (i,j)).1 ++
        EdgeVector.wire (ks (j,i)).2).length = 2 * l.length * L := by
    induction l with
    | nil => simp
    | cons j js ih =>
      simp only [List.flatMap_cons, List.length_append, left, right, ih, List.length_cons]
      ring
  simpa [send, ks, L] using lengths (Finset.univ.erase i).toList

abbrev Tape (I J : Type) (κ : ℕ) (T Z : Type) :=
  Edge.Aux I (J → Bit) (EdgeVector.Coins κ) T Z

def judge (C : Edge.Client I Q (J → Bit) M T) (p : Edge.Pivot I)
    (h : I) (dummy : Q × (J → Bit)) (A : Adversary I (Key κ B) M Z)
    (world : Bool) (s : Finset (I × I)) (d : I × I) (u : Tape I J κ T Z) (k : Key κ B) : Bool :=
  let v := Edge.scene C (DPF G c e) p h dummy s (A.pick u.1 world) u.2.1 u.2.2.1 u.2.2.2
  A.judge u.1 (Function.update v d (Edge.embed (Edge.role h d) k))

variable [DecidableEq J] [Fintype J] [Fintype Z] [Fintype T]

def test (C : Edge.Client I Q (J → Bit) M T) (p : Edge.Pivot I)
    (h : I) (dummy : Q × (J → Bit)) (A : Adversary I (Key κ B) M Z)
    (world : Bool) (s : Finset (I × I)) (d : I × I) (b : Bool) : Sample κ B → ℚ :=
  prgTest G c e (Edge.role h d) (Edge.ask C p dummy A.cast world d)
    (judge G c e C p h dummy A world s d) b

theorem test_range [Nonempty Z] [Nonempty T]
    (C : Edge.Client I Q (J → Bit) M T) (p : Edge.Pivot I)
    (h : I) (dummy : Q × (J → Bit)) (A : Adversary I (Key κ B) M Z)
    (world : Bool) (s : Finset (I × I)) (d : I × I) (b : Bool) (x : Sample κ B) :
    0 ≤ test G c e C p h dummy A world s d b x ∧
      test G c e C p h dummy A world s d b x ≤ 1 :=
  EdgeVector.range G c e _ _ (judge G c e C p h dummy A world s d) b x

def TreeBounds (C : Edge.Client I Q (J → Bit) M T) (p : Edge.Pivot I)
    (h : I) (dummy : Q × (J → Bit)) (A : Adversary I (Key κ B) M Z)
    (δ : ℚ) (world : Bool) : List (I × I) → Prop
  | [] => True
  | d :: ds =>
    (∀ b, |VectorSecurity.gap G (test G c e C p h dummy A world ds.toFinset d b)| ≤ δ) ∧
    TreeBounds C p h dummy A δ world ds

def Bounds (C : Edge.Client I Q (J → Bit) M T) (p : Edge.Pivot I)
    (h : I) (dummy : Q × (J → Bit)) (A : Adversary I (Key κ B) M Z) (δ : ℚ) : Prop :=
  ∀ world, TreeBounds G c e C p h dummy A δ world (Edge.boundary h).toList

theorem subkey (C : Edge.Client I Q (J → Bit) M T) (p : Edge.Pivot I)
    (h : I) (dummy : Q × (J → Bit)) (A : Adversary I (Key κ B) M Z)
    (δ : ℚ) (world : Bool) (ds : List (I × I))
    (bd : TreeBounds G c e C p h dummy A δ world ds) :
    Edge.losses C (DPF G c e) p h dummy A.cast world (2 * ((q : ℚ)+1) * δ) ds := by
  induction ds with
  | nil => exact True.intro
  | cons d ds ih =>
    rw [TreeBounds] at bd
    rw [Edge.losses]
    exact ⟨gap_bound G c e (Edge.role h d) (Edge.ask C p dummy A.cast world d)
      (judge G c e C p h dummy A world ds.toFinset d) δ bd.1, ih bd.2⟩

theorem security {C : Edge.Client I Q (J → Bit) M T} (p : Edge.Pivot I)
    {h : I} (pr : Edge.PrivatePIR C h) (dummy : Q × (J → Bit))
    (A : Adversary I (Key κ B) M Z) (δ : ℚ) (bd : Bounds G c e C p h dummy A δ) :
    |Edge.real C (DPF G c e) p h A.cast false - Edge.real C (DPF G c e) p h A.cast true| ≤
      8 * ((Fintype.card I - 1 : ℕ) : ℚ) * ((q : ℚ) + 1) * δ := by
  have h' := Edge.security (DPF G c e) p pr dummy A.cast (2 * ((q : ℚ)+1) * δ)
    (fun world => subkey G c e C p h dummy A δ world _ (bd world))
  exact h'.trans (le_of_eq (by ring))

end EdgeFinal
