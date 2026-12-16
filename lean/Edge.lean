import Mean
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
/-!
A pointwise compiler from linear PIR to a sharing of a point function.
Everything here works over general additive commutative groups.  The PIR
coefficient vector may already absorb the scalar point value.  We model
rows by functions and sample all entries independently, including dummy
diagonal entries.  Only nondiagonal entries are ever sent to a party.
-/
noncomputable section
namespace Edge
open Finset

variable {I Q X V F K R T M : Type}

/-- A fixed pivot for each row, always different from its source. -/
structure Pivot (I : Type) where
  choose : I → I
  different : ∀ i, choose i ≠ i

/-- An instance exists for any party set of size at least two. -/
def pivot [Nontrivial I] : Pivot I :=
  ⟨fun i => Classical.choose (exists_ne i), fun i => Classical.choose_spec (exists_ne i)⟩

/-- The client needs no database. Its payload already includes the point value. -/
structure Client (I Q V M T : Type) where
  qry : M → T → I → Q
  payload : M → T → I → V

/-- On row i, input x and query v this is inner product with Ans_i(e_x,v). -/
abbrev Weights (I X Q V F : Type) [AddCommGroup V] [AddCommGroup F] :=
  I → X → Q → (V →+ F)

/-- The two local evaluations use opposite key roles. -/
structure Two (Q V K R : Type) where
  gen : Q → V → R → K × K
  left : K → Q → V
  right : K → Q → V

abbrev Pads (I V : Type) := I → I → V
abbrev Coins (I R : Type) := (I × I) → R
abbrev PairKeys (I K : Type) := (I × I) → K × K
abbrev View (I K : Type) := (I × I) → Option K × Option K
abbrev Local (I K : Type) := I → Option (K × K)

variable [DecidableEq I] [Fintype I] [AddCommGroup V] [AddCommGroup F]

def split (p : Pivot I) (c : I → V) (m : Pads I V) (i j : I) : V :=
  m i j + if j = p.choose i then c i - ∑ k ∈ univ.erase i, m i k else 0

theorem split_total (p : Pivot I) (c : I → V) (m : Pads I V) (i : I) :
    ∑ j ∈ univ.erase i, split p c m i j = c i := by
  simp [split, sum_add_distrib, p.different]

/-- An additive identity supplying exactly the linear PIR hypothesis used. -/
def CorrectPIR (C : Client I Q V M T) (W : Weights I X Q V F) (goal : M → X → F) :=
  ∀ a t x, ∑ i, W i x (C.qry a t i) (C.payload a t i) = goal a x

def CorrectTwo [DecidableEq Q] (D : Two Q V K R) :=
  ∀ q v r u, D.left (D.gen q v r).1 u + D.right (D.gen q v r).2 u =
    if u = q then v else 0

def inputs (p : Pivot I) (q : I → Q) (c : I → V) (m : Pads I V)
    (e : I × I) : Q × V := (q e.1, split p c m e.1 e.2)

def generate (D : Two Q V K R) (msg : I × I → Q × V)
    (r : Coins I R) : PairKeys I K :=
  fun e => D.gen (msg e).1 (msg e).2 (r e)

/-- At neighbor j the outgoing left key and incoming right key, in this order. -/
def distribute (k : PairKeys I K) (i : I) : Local I K :=
  fun j => if j = i then none else some ((k (i,j)).1, (k (j,i)).2)

variable [Fintype Q]

def foldKey (W : Weights I X Q V F) (E : K → Q → V) (i : I) (x : X) (k : K) : F :=
  ∑ v, W i x v (E k v)

def eval (D : Two Q V K R) (W : Weights I X Q V F) (i : I)
    (x : X) (key : Local I K) : F :=
  ∑ j, match key j with
    | none => 0
    | some pair => foldKey W D.left i x pair.1 + foldKey W D.right j x pair.2

omit [DecidableEq I] [Fintype I] in
theorem select [DecidableEq Q] {D : Two Q V K R} (ok : CorrectTwo D)
    (W : Weights I X Q V F) (i : I) (x : X) (q : Q) (v : V) (r : R) :
    foldKey W D.left i x (D.gen q v r).1 +
    foldKey W D.right i x (D.gen q v r).2 = W i x q v := by
  unfold foldKey
  rw [← sum_add_distrib]
  unfold CorrectTwo at ok
  simp_rw [← map_add, ok]
  calc
    _ = ∑ u, if u = q then W i x u v else 0 := by
      apply sum_congr rfl
      intro u _
      split <;> simp
    _ = _ := by simp

theorem order_edges (l r : I → I → F) :
    (∑ i, ∑ j, if j = i then 0 else l i j + r j i) =
      ∑ i, ∑ j ∈ univ.erase i, (l i j + r i j) := by
  have off (i : I) (f : I → F) :
      (∑ j ∈ univ.erase i, f j) = ∑ j, if j = i then 0 else f j := by
    rw [← Finset.sum_erase univ (a := i) (f := fun j => if j = i then 0 else f j)
      (by simp)]
    apply Finset.sum_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  simp_rw [off]
  have piece (x y : F) (j i : I) :
      (if j = i then (0 : F) else x + y) =
        (if j = i then 0 else x) + (if j = i then 0 else y) := by
    split <;> simp
  simp_rw [piece, sum_add_distrib]
  congr 1
  rw [sum_comm]
  simp_rw [eq_comm]

theorem reconstruct [DecidableEq Q] {D : Two Q V K R} (ok : CorrectTwo D)
    {C : Client I Q V M T} {W : Weights I X Q V F} {goal : M → X → F}
    (pir : CorrectPIR C W goal) (p : Pivot I)
    (a : M) (t : T) (m : Pads I V) (r : Coins I R) (x : X) :
    let k := generate D (inputs p (C.qry a t) (C.payload a t) m) r
    (∑ i, eval D W i x (distribute k i)) = goal a x := by
  intro k
  calc
    _ = ∑ i, ∑ j, if j = i then 0 else
        foldKey W D.left i x (k (i,j)).1 + foldKey W D.right j x (k (j,i)).2 := by
      apply sum_congr rfl
      intro i _
      unfold eval distribute
      apply sum_congr rfl
      intro j _
      by_cases h : j = i <;> simp [h]
    _ = ∑ i, ∑ j ∈ univ.erase i, (foldKey W D.left i x (k (i,j)).1 +
        foldKey W D.right i x (k (i,j)).2) :=
      order_edges (fun i j => foldKey W D.left i x (k (i,j)).1)
        (fun i j => foldKey W D.right i x (k (i,j)).2)
    _ = ∑ i, W i x (C.qry a t i) (C.payload a t i) := by
      apply sum_congr rfl
      intro i _
      simp only [k, generate, inputs, select ok, ← map_sum, split_total]
    _ = goal a x := pir a t x

/-- A cryptographic view consists of exactly the visible endpoints. -/
def project (h : I) (e : I × I) (k : K × K) : Option K × Option K :=
  if e.1 = e.2 then (none,none) else
    (if e.1 = h then none else some k.1, if e.2 = h then none else some k.2)

def observe (h : I) (k : PairKeys I K) : View I K := fun e => project h e (k e)

/-- Any member of the coalition can recover their actual local key. -/
def readOut (i : I) (v : View I K) : Local I K :=
  fun j => Option.map₂ Prod.mk (v (i,j)).1 (v (j,i)).2

omit [Fintype I] in
theorem readOut_observe (h : I) (k : PairKeys I K) (i : I) (hi : i ≠ h) :
    readOut i (observe h k) = distribute k i := by
  funext j
  by_cases e : j = i
  · subst j
    simp [readOut, observe, project, distribute]
  · simp [readOut, observe, project, distribute, e, Ne.symm e, hi]

def localBits (i : I) (subkeyBits : ℕ) := 2 * (univ.erase i).card * subkeyBits

theorem localBits_exact (i : I) (κ q B : ℕ) :
    localBits i (κ + q*(κ+2) + B) =
      2 * (Fintype.card I - 1) * (κ + q*(κ+2) + B) := by
  simp [localBits]

/-- Coupling of PIR queries on every visible server. -/
def PrivatePIR (C : Client I Q V M T) (h : I) : Prop :=
  ∀ a b : M, ∃ π : Equiv.Perm T, ∀ t i, i ≠ h → C.qry a t i = C.qry b (π t) i

end Edge
