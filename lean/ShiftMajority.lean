import ShiftPIR

/-!
The mod-two subset transform of the majority function on an odd number
of inputs. The identity is proved directly by counting supersets.
-/
namespace ShiftPIR
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def maj (S : Finset I) : Bit :=
  if Fintype.card I < 2 * S.card then 1 else 0

def majorityCoeff (S : Finset I) : Bit :=
  ∑ T ∈ S.powerset, maj T

omit [DecidableEq I] in
theorem majority_support {S : Finset I} (h : majorityCoeff S ≠ 0) :
    Fintype.card I < 2 * S.card := by
  by_contra hh
  apply h
  apply sum_eq_zero
  intro T hT
  have le := card_le_card (mem_powerset.mp hT)
  exact if_neg (by omega)

theorem majority_compl (odd : Odd (Fintype.card I)) (T : Finset I) :
    maj Tᶜ + maj T = 1 := by
  have h := card_compl_add_card T
  have ho := Nat.odd_iff.mp odd
  unfold maj
  split <;> split <;> first | omega | simp

omit [Fintype I] in
theorem parity_powerset (R : Finset I) :
    ∑ _ ∈ R.powerset, (1 : Bit) = if R = ∅ then 1 else 0 := by
  rw [sum_const, card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (2 : Bit) = 0 by decide]
  by_cases h : R = ∅
  · simp [h]
  · rw [if_neg h, zero_pow (mt card_eq_zero.mp h)]

theorem sum_powerset_filter (R : Finset I) (f : Finset I → Bit) :
    ∑ T ∈ R.powerset, f T = ∑ T, if T ⊆ R then f T else 0 := by
  rw [← sum_filter]
  congr 1
  ext
  simp

theorem parity_superset (R : Finset I) :
    ∑ S : Finset I, (if R ⊆ S then (1 : Bit) else 0) = if R = univ then 1 else 0 := by
  let e : Equiv.Perm (Finset I) :=
    ⟨fun S => Sᶜ, fun S => Sᶜ, compl_compl, compl_compl⟩
  calc
    _ = ∑ S : Finset I, if S ⊆ Rᶜ then (1 : Bit) else 0 := by
      apply Fintype.sum_equiv e
      intro S
      change _ = if Sᶜ ⊆ Rᶜ then _ else _
      simp only [compl_subset_compl]
    _ = _ := by
      rw [← sum_powerset_filter _ (fun _ => (1 : Bit)), parity_powerset]
      simp only [compl_eq_empty_iff]

theorem majority_upper (R : Finset I) :
    ∑ S : Finset I, (if R ⊆ S then majorityCoeff S else 0) =
    ∑ T ∈ R.powerset, maj Tᶜ := by
  let e : Equiv.Perm (Finset I) :=
    ⟨fun S => Sᶜ, fun S => Sᶜ, compl_compl, compl_compl⟩
  calc
    _ = ∑ S : Finset I, ∑ T : Finset I, (if R ∪ T ⊆ S then (1 : Bit) else 0) * maj T := by
      apply sum_congr rfl
      intro S _
      unfold majorityCoeff
      rw [sum_powerset_filter]
      by_cases h : R ⊆ S
      · simp [union_subset_iff, h, ite_mul]
      · simp [union_subset_iff, h]
    _ = ∑ T : Finset I, (if R ∪ T = univ then (1 : Bit) else 0) * maj T := by
      rw [sum_comm]
      apply sum_congr rfl
      intro T _
      rw [← sum_mul, parity_superset]
    _ = _ := by
      rw [sum_powerset_filter]
      apply Fintype.sum_equiv e
      intro T
      have hh : R ∪ T = univ ↔ Tᶜ ⊆ R := by
        constructor
        · intro h i hi
          have hm : i ∈ R ∪ T := h.symm ▸ mem_univ i
          exact (mem_union.mp hm).resolve_right (mem_compl.mp hi)
        · intro h
          ext i
          simp only [mem_univ, iff_true, mem_union]
          exact or_iff_not_imp_right.mpr (fun hn => h (mem_compl.mpr hn))
      change _ = if Tᶜ ⊆ R then maj Tᶜᶜ else 0
      simp [hh, ite_mul]

theorem majority_delta (odd : Odd (Fintype.card I)) (g : Finset I → Bit) :
    ∑ S : Finset I, majorityCoeff S * ((∑ R ∈ S.powerset, g R) + g S) = g ∅ := by
  have he (R : Finset I) :
      (∑ S : Finset I, if R ⊆ S then majorityCoeff S else 0) + majorityCoeff R =
        if R = ∅ then 1 else 0 := by
    rw [majority_upper, majorityCoeff, ← sum_add_distrib]
    simp_rw [majority_compl odd]
    exact parity_powerset R
  simp only [mul_add, sum_add_distrib]
  have hex (S : Finset I) :
      majorityCoeff S * ∑ R ∈ S.powerset, g R =
        ∑ R, (if R ⊆ S then majorityCoeff S else 0) * g R := by
    rw [sum_powerset_filter, mul_sum]
    simp [ite_mul, mul_ite]
  simp_rw [hex]
  rw [sum_comm, ← sum_add_distrib]
  calc
    _ = ∑ R : Finset I, if R = ∅ then g R else 0 := by
      apply sum_congr rfl
      intro R _
      rw [← sum_mul, ← add_mul, he]
      simp [ite_mul]
    _ = g ∅ := Fintype.sum_ite_eq' _ _

end ShiftPIR
