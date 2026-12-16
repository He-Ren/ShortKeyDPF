import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
Two-server PIR from a bounded-degree shift polynomial, over the binary field.
All uniformity claims are equalities of raw finite sums of arbitrary tests.
The query and answer types contain exactly the coordinates transmitted.
-/
namespace ShiftPIR

open Finset
abbrev Bit := ZMod 2
abbrev Word (X : Type) := X → Bit
abbrev Label {X I : Type} (H : I → Finset X) := (i : I) × {U : Finset X // U ⊆ H i}
abbrev Query {X I : Type} (H : I → Finset X) := Label H → Bit
abbrev Small (X : Type) (b : ℕ) := {U : Finset X // U.card ≤ b}
abbrev Answer (X : Type) (b : ℕ) := Small X b → Bit

theorem twice (x : Bit) : x + x = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 from by decide, zero_mul]

theorem dichotomy (x : Bit) : x = 0 ∨ x = 1 := by
  have h := ZMod.val_lt x
  rcases (show x.val = 0 ∨ x.val = 1 by omega) with h0|h1
  · left
    exact ZMod.val_injective 2 (h0.trans ZMod.val_zero.symm)
  · right
    exact ZMod.val_injective 2 (h1.trans (ZMod.val_one 2).symm)

variable {X I : Type} {b : ℕ} {H : I → Finset X}

def mono (z : Word X) (U : Finset X) : Bit := ∏ p ∈ U, z p

def shift (H : I → Finset X) (z : Word X) : Query H := fun l => mono z l.2.1

def readLabel [DecidableEq X] (q : Query H) (i : I) (U : Finset X) : Bit :=
  if h : U ⊆ H i then q ⟨i, U, h⟩ else 0

def translate [DecidableEq X] (q : Query H) (x : Word X) : Query H :=
  fun l => ∑ V ∈ l.2.1.powerset, readLabel q l.1 V * mono (1 + x) (l.2.1 \ V)

variable [DecidableEq X]

theorem translate_add (q q' : Query H) (x : Word X) :
    translate (q + q') x = translate q x + translate q' x := by
  funext l
  simp only [translate, Pi.add_apply, ← sum_add_distrib]
  apply sum_congr rfl
  intro V hV
  have h : V ⊆ H l.1 := (mem_powerset.mp hV).trans l.2.2
  simp only [readLabel, dif_pos h, Pi.add_apply, add_mul]

theorem translate_shift (H : I → Finset X) (a x : Word X) :
    translate (shift H a) x = shift H (a + (1 + x)) := by
  funext l
  change _ = ∏ p ∈ l.2.1, (a p + (1 + x) p)
  rw [prod_add]
  apply sum_congr rfl
  intro V hV
  have h : V ⊆ H l.1 := (mem_powerset.mp hV).trans l.2.2
  simp only [readLabel, dif_pos h, shift, mono]

/-- Translation of the actual two queries, not an abstract oracle for the shift. -/
theorem translated_pair (q : Query H) (a x : Word X) :
    translate (q + shift H a) x = translate q x + shift H (a + (1 + x)) := by
  rw [translate_add, translate_shift]

variable [Fintype X]

omit [DecidableEq X] in
theorem indicator (a x : Word X) :
    mono (a + (1 + x)) univ = if x = a then 1 else 0 := by
  split
  next h =>
    subst x
    apply prod_eq_one
    intro i _
    simp only [Pi.add_apply, Pi.one_apply]
    rw [add_comm 1, ← add_assoc, twice, zero_add]
  next h =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    simp only [Pi.add_apply, Pi.one_apply]
    rcases dichotomy (x i) with h₁|h₁ <;> rcases dichotomy (a i) with h₂|h₂ <;>
      simp only [h₁, h₂] at hi ⊢ <;> first | exact (hi rfl).elim | decide

/-- Evaluation of a degree-b coefficient vector. -/
def decode (ans : Answer X b) (u : Word X) : Bit :=
  ∑ J, ans J * mono u J.1

def shiftedCoeff (x : Word X) (U J : Small X b) : Bit :=
  if J.1 ⊆ U.1 then mono (1+x) (U.1 \ J.1) else 0

theorem expand_mono (u x : Word X) (U : Small X b) :
    ∑ J, shiftedCoeff x U J * mono u J.1 = mono (u+(1+x)) U.1 := by
  change _ = ∏ p ∈ U.1, (u p + (1+x) p)
  rw [prod_add]
  simp only [shiftedCoeff, ite_mul, zero_mul, ← sum_filter]
  apply sum_bij (fun J _ => J.1)
  · intro J hJ
    exact mem_powerset.mpr (mem_filter.mp hJ).2
  · intro J _ K _ e
    exact Subtype.ext e
  · intro J hJ
    have h := mem_powerset.mp hJ
    exact ⟨⟨J, (card_le_card h).trans U.2⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  · intro J _
    exact mul_comm _ _

/-- Each query supplies the coefficients of the polynomial in z. -/
abbrev Coeff (H : I → Finset X) (b : ℕ) := Query H → Answer X b

def hasShift (F : Coeff H b) : Prop :=
  ∀ (z : Word X) (y : Query H),
    decode (F (y + shift H z)) z + decode (F y) z = mono z univ

def row (F : Coeff H b) (q : Query H) (x : Word X) : Answer X b :=
  fun J => ∑ U, F (translate q x) U * shiftedCoeff x U J

theorem row_decode (F : Coeff H b) (q : Query H) (x u : Word X) :
    decode (row F q x) u = decode (F (translate q x)) (u + (1+x)) := by
  simp only [decode, row, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [← mul_sum, expand_mono]

def answer (F : Coeff H b) (D : Word X → Bit) (q : Query H) : Answer X b :=
  fun J => ∑ x, D x * row F q x J

theorem answer_add (F : Coeff H b) (D D' : Word X → Bit) (q : Query H) :
    answer F (D + D') q = answer F D q + answer F D' q := by
  funext J
  simp only [answer, Pi.add_apply, add_mul, sum_add_distrib]

omit [DecidableEq X] in
theorem decode_add (u : Word X) (v w : Answer X b) :
    decode (v + w) u = decode v u + decode w u := by
  simp only [decode, Pi.add_apply, add_mul, sum_add_distrib]

theorem answer_decode (F : Coeff H b) (D : Word X → Bit) (q : Query H) (u : Word X) :
    decode (answer F D q) u = ∑ x, D x * decode (F (translate q x)) (u + (1+x)) := by
  unfold answer decode
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  exact congrArg (D x * ·) (row_decode F q x u)

theorem pir_correct (F : Coeff H b) (hF : hasShift F) (D : Word X → Bit)
    (a : Word X) (q : Query H) :
    decode (answer F D q) a + decode (answer F D (q + shift H a)) a = D a := by
  rw [add_comm, answer_decode, answer_decode, ← sum_add_distrib]
  calc
    _ = ∑ x, if x = a then D x else 0 := by
      apply sum_congr rfl
      intro x _
      rw [translated_pair, ← mul_add, hF, indicator]
      split <;> simp
    _ = D a := Fintype.sum_ite_eq' _ _

variable [Fintype I] [DecidableEq I]

theorem query_uniform (s : Query H) (test : Query H → ℕ) :
    ∑ q, test (q+s) = ∑ q, test q :=
  Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)

def singleView (H : I → Finset X) (side : Bool) (a : Word X) (q : Query H) : Query H :=
  if side then q + shift H a else q

omit [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] in
theorem couple (H : I → Finset X) (side : Bool) (a b : Word X) :
    ∃ π : Equiv.Perm (Query H), ∀ q, singleView H side a q = singleView H side b (π q) := by
  cases side
  · exact ⟨Equiv.refl _, fun _ => rfl⟩
  · refine ⟨(Equiv.addRight (shift H a)).trans (Equiv.subRight (shift H b)), fun q => ?_⟩
    exact (sub_add_cancel _ _).symm

theorem pir_private (H : I → Finset X) (side : Bool) (a a' : Word X)
    (test : Query H → ℕ) :
    ∑ q, test (singleView H side a q) = ∑ q, test (singleView H side a' q) := by
  cases side <;> simp [singleView, query_uniform]

omit [DecidableEq I] in
theorem query_bits (H : I → Finset X) :
    Fintype.card (Label H) = ∑ i, 2 ^ (H i).card := by
  rw [Fintype.card_sigma]
  apply sum_congr rfl
  intro i _
  rw [Fintype.card_subtype]
  have e : univ.filter (fun U : Finset X => U ⊆ H i) = (H i).powerset := by
    ext U
    simp
  rw [e, card_powerset]

theorem answer_bits (X : Type) [Fintype X] [DecidableEq X] (b : ℕ) :
    Fintype.card (Small X b) = ∑ j ∈ range (b+1), (Fintype.card X).choose j := by
  rw [Fintype.card_subtype]
  let A := univ.filter (fun U : Finset X => U.card ≤ b)
  have hh : ∀ U ∈ A, card U ∈ range (b+1) := by
    intro U hU
    exact mem_range.mpr (Nat.lt_succ.mpr (mem_filter.mp hU).2)
  have hsum := sum_fiberwise_of_maps_to hh (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at hsum
  rw [← hsum]
  apply sum_congr rfl
  intro j hj
  have eq : A.filter (fun U => card U = j) = powersetCard j (univ : Finset X) := by
    ext U
    simp only [A, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact and_iff_right_of_imp (fun h => h.symm ▸ Nat.le_of_lt_succ (mem_range.mp hj))
  rw [eq, card_powersetCard, card_univ]

end ShiftPIR
