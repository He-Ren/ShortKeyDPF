import EdgeFinal
import Mathlib.Data.Fin.Tuple.Basic
/-!
A direct switch to uniform endpoint strings halves the generic loss.
There is only one PRG test per edge and outer world. The auxiliary scheme
with an empty query is used only inside the proof, with no change to the
real keys or the user's tape.
-/
noncomputable section
namespace EdgeDirect
open NestedDPF NestedDPF.Tree TreePRG VectorTree EdgeVector EdgeFinal LiftPIR
variable {κ q B : ℕ} {Q J I M T Z U : Type}

abbrev Fresh (κ q B : ℕ) := (Fin q → Correction κ) × Payload B
abbrev Tape (κ q B : ℕ) := EdgeVector.Coins κ × Fresh κ q B

def word (s : Fresh κ q B) : CW κ B := ⟨List.ofFn s.1, s.2⟩

theorem ideal (f : VectorSecurity.Test κ B) (q : ℕ) :
    avg (fun s : Fresh κ q B => VectorSecurity.yes (f (word s))) =
    VectorSecurity.ideal q f := by
  induction q generalizing f with
  | zero => rw [avg_prod]; simp [word, VectorSecurity.ideal, avg_const]
  | succ q ih =>
    rw [avg_prod, ← avg_equiv (Fin.consEquiv (fun _ : Fin (q+1) => Correction κ)), avg_prod,
      VectorSecurity.ideal]
    apply congrArg avg
    funext c
    rw [← ih, avg_prod]
    simp [word, List.ofFn_succ, Fin.consEquiv, consCW]

variable (G : Long κ B) (c : Q ≃ Root q) (e : J ≃ Fin B)

/-- The empty query is a marker for a uniform endpoint. The second
copy has no significance, since the coalition sees exactly one copy. -/
def padded : Edge.Two (Option Q) (J → Bit) (Key κ B) (Tape κ q B) where
  gen a v r :=
    match a with
    | some x => (DPF G c e).gen x v r.1
    | none => let k := (r.1.1, word r.2); (k,k)
  left k a := match a with
    | some x => (DPF G c e).left k x
    | none => 0
  right k a := match a with
    | some x => (DPF G c e).right k x
    | none => 0

theorem real_round [Fintype U] (b : Bool) (msg : U → Bool → Q × (J → Bit))
    (f : U → Key κ B → Bool) :
    Edge.experiment (padded G c e) b (fun u d => (some (msg u d).1, (msg u d).2))
      (fun u k => VectorSecurity.yes (f u k)) false =
    Edge.experiment (DPF G c e) b msg (fun u k => VectorSecurity.yes (f u k)) false := by
  unfold Edge.experiment
  apply congrArg avg
  funext u
  rw [avg_prod]
  simp only [padded, avg_const]

theorem ideal_round [Fintype U] (b : Bool) (f : U → Key κ B → Bool) :
    Edge.experiment (padded G c e) b (fun _ _ => (none,0))
      (fun u k => VectorSecurity.yes (f u k)) true =
    avg (fun u => avg (fun r => VectorSecurity.ideal q (fun w => f u (r,w)))) := by
  unfold Edge.experiment
  apply congrArg avg
  funext u
  rw [avg_prod, avg_prod]
  cases b <;> simp only [padded, Edge.endpoint, if_true, Bool.false_eq_true, if_false, avg_const]
  all_goals
    apply congrArg avg
    funext r
    exact ideal (fun w => f u (r,w)) q

def wide (C : Edge.Client I Q (J → Bit) M T) : Edge.Client I (Option Q) (J → Bit) M T where
  qry a t i := some (C.qry a t i)
  payload := C.payload

variable [DecidableEq I] [Fintype I]
variable (C : Edge.Client I Q (J → Bit) M T) (p : Edge.Pivot I)
variable (h : I) (A : Adversary I (Key κ B) M Z)

omit [DecidableEq I] [Fintype I] in
theorem couple (pr : Edge.PrivatePIR C h) : Edge.PrivatePIR (wide C) h := by
  intro a b
  obtain ⟨π, hp⟩ := pr a b
  exact ⟨π, fun t i hi => congrArg some (hp t i hi)⟩

abbrev Aux (I J : Type) (κ q B : ℕ) (T Z : Type) :=
  Edge.Aux I (J → Bit) (Tape κ q B) T Z

def message (world : Bool) (d : I × I) (u : Aux I J κ q B T Z) (_ : Bool) : Q × (J → Bit) :=
  let a := A.pick u.1 world
  Edge.inputs p (C.qry a u.2.1) (C.payload a u.2.1) u.2.2.1 d

def judge (world : Bool) (s : Finset (I × I)) (d : I × I)
    (u : Aux I J κ q B T Z) (k : Key κ B) : Bool :=
  let v := Edge.scene (wide C) (padded G c e) p h (none,0) s
    (A.pick u.1 world) u.2.1 u.2.2.1 u.2.2.2
  A.judge u.1 (Function.update v d (Edge.embed (Edge.role h d) k))

variable [DecidableEq J] [Fintype J] [Fintype T] [Fintype Z]

def test (world : Bool) (s : Finset (I × I)) (d : I × I) : Sample κ B → ℚ :=
  prgTest G c e (Edge.role h d) (message C p A world d)
    (judge G c e C p h A world s d) false

theorem range [Nonempty Z] [Nonempty T] (world : Bool)
    (s : Finset (I × I)) (d : I × I) (x : Sample κ B) :
    0 ≤ test G c e C p h A world s d x ∧ test G c e C p h A world s d x ≤ 1 :=
  EdgeVector.range G c e _ _ (judge G c e C p h A world s d) false x

theorem round (world : Bool) (s : Finset (I × I)) (d : I × I) :
    Edge.challengeGap (padded G c e) (Edge.role h d)
      (Edge.ask (wide C) p (none,0) A.cast world d)
      (Edge.answer (wide C) (padded G c e) p h (none,0) A.cast world s d) =
    ((q : ℚ)+1) * |VectorSecurity.gap G (test G c e C p h A world s d)| := by
  let f := judge G c e C p h A world s d
  let msg := message (q := q) C p A world d
  let b := Edge.role h d
  change |Edge.experiment (padded G c e) b (fun u t => (some (msg u t).1, (msg u t).2))
      (fun u k => VectorSecurity.yes (f u k)) false -
    Edge.experiment (padded G c e) b (fun _ _ => (none,0))
      (fun u k => VectorSecurity.yes (f u k)) true| = _
  rw [real_round, ideal_round, EdgeVector.scale, abs_mul,
    abs_of_nonneg (by positivity : (0:ℚ) ≤ q+1)]
  rfl

def TreeBounds (δ : ℚ) (world : Bool) : List (I × I) → Prop
  | [] => True
  | d :: ds =>
    |VectorSecurity.gap G (test G c e C p h A world ds.toFinset d)| ≤ δ ∧
    TreeBounds δ world ds

def Bounds (δ : ℚ) : Prop :=
  ∀ world, TreeBounds G c e C p h A δ world (Edge.boundary h).toList

theorem per_edge (δ : ℚ) (world : Bool) (ds : List (I × I))
    (bd : TreeBounds G c e C p h A δ world ds) :
    Edge.losses (wide C) (padded G c e) p h (none,0) A.cast world (((q : ℚ)+1) * δ) ds := by
  induction ds with
  | nil => exact True.intro
  | cons d ds ih =>
    rw [TreeBounds] at bd
    rw [Edge.losses, round]
    exact ⟨mul_le_mul_of_nonneg_left bd.1 (by positivity), ih bd.2⟩

theorem real (b : Bool) :
    Edge.real (wide C) (padded G c e) p h A.cast b =
    Edge.real C (DPF G c e) p h A.cast b := by
  unfold Edge.real
  apply congrArg avg
  funext z
  apply congrArg avg
  funext t
  apply congrArg avg
  funext m
  let E := Equiv.arrowProdEquivProdArrow (I × I) (fun _ => EdgeVector.Coins κ)
    (fun _ => Fresh κ q B)
  rw [← avg_equiv E.symm, avg_prod]
  apply congrArg avg
  funext r
  let a := A.cast.pick z b
  exact avg_const (A := I × I → Fresh κ q B)
    (A.cast.test z (Edge.observe h (Edge.generate (DPF G c e)
      (Edge.inputs p (C.qry a t) (C.payload a t) m) r)))

theorem security (pr : Edge.PrivatePIR C h) (δ : ℚ) (bd : Bounds G c e C p h A δ) :
    |Edge.real C (DPF G c e) p h A.cast false - Edge.real C (DPF G c e) p h A.cast true| ≤
      4 * ((Fintype.card I - 1 : ℕ) : ℚ) * ((q : ℚ) + 1) * δ := by
  rw [← real, ← real]
  have sec := Edge.security (padded G c e) p (couple C h pr) (none,0) A.cast (((q : ℚ)+1)*δ)
    (fun world => per_edge G c e C p h A δ world _ (bd world))
  exact sec.trans (le_of_eq (by ring))

end EdgeDirect
