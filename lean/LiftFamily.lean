import LiftData
import LiftShift
import LiftBinomial
import ShiftDelta

/-!
Uniform asymptotic PIR bounds from finite coverage systems and parity witnesses.
The small-address case is handled by the degree-zero polynomial y_{0,X}.
-/
noncomputable section
namespace LiftPIR
open Finset ShiftPIR

def singleGroup (n : ℕ) : Fin 1 → Finset (Fin n) := fun _ => univ

def smallCoeff (n : ℕ) : Coeff (singleGroup n) 0 :=
  fun y _ => y ⟨0,univ,Subset.rfl⟩

theorem small_decode (n : ℕ) (y : Query (singleGroup n)) (z : Word (Fin n)) :
    decode (smallCoeff n y) z = y ⟨0,univ,Subset.rfl⟩ := by
  let e : Small (Fin n) 0 := ⟨∅,by simp⟩
  unfold decode
  rw [sum_eq_single e]
  · simp [smallCoeff, e, mono]
  · intro J _ hne
    exact (hne (Subtype.ext (card_eq_zero.mp (Nat.eq_zero_of_le_zero J.2)))).elim
  · intro h
    exact (h (mem_univ _)).elim

theorem small_shift (n : ℕ) : hasShift (smallCoeff n) := by
  intro z y
  rw [small_decode, small_decode, Pi.add_apply]
  rw [add_right_comm, ShiftPIR.twice, zero_add]
  rfl

theorem upload_budget {n k s t d : ℕ} (hk : 0 < k) (hn : 0 < n)
    (ht : threshold k * (t-1) ≤ n) (hs : s ≤ 2*t+1)
    (A : Fin s → Finset (Fin n)) (ha : ∀ i, (A i).card ≤ d) :
    ∑ i, 2^(A i).card ≤ (5*2^d) * n := by
  have hk' : 1 ≤ threshold k := (show 1 ≤ 6 by decide).trans (threshold_large hk).le
  have hl : t - 1 ≤ n := by
    apply le_trans _ ht
    simpa only [one_mul] using Nat.mul_le_mul_right (t-1) hk'
  have hs' : s ≤ 5*n := by omega
  calc
    _ ≤ ∑ _i : Fin s, 2^d := sum_le_sum fun i _ =>
       Nat.pow_le_pow_right (by decide) (ha i)
    _ = s * 2^d := by simp
    _ ≤ 5*n*2^d := Nat.mul_le_mul_right _ hs'
    _ = _ := by ring

/-- The stronger unscaled answer guarantee is retained at the two-server level. -/
theorem design_at {k d : ℕ} (hk : 0 < k)
    (hD : ∀ n : ℕ, threshold k ≤ n →
      ∃ (t s : ℕ) (A : Fin s → Finset (Fin n)),
        0 < t ∧ threshold k*(t-1) ≤ n ∧ s ≤ 2*t+1 ∧ Odd s ∧
        (∀ i, (A i).card ≤ d) ∧ Coverage A (3*t) ∧ Nonempty (Witness A))
    (n : ℕ) (hn : 0 < n) :
    ∃ (s b : ℕ) (A : Fin s → Finset (Fin n)) (F : Coeff A b),
      hasShift F ∧ (∑ i, 2 ^ (A i).card) ≤ (5*2^d + 2^(threshold k))*n ∧
      (∑ j ∈ range (b+1), n.choose j)^k ≤ 2^n := by
  let C := 5*2^d + 2^(threshold k)
  by_cases hnk : threshold k ≤ n
  · obtain ⟨t,s,A,ht,htn,hs,ho,ha,hcov,⟨W⟩⟩ := hD n hnk
    refine ⟨s,3*t,A,collect W (3*t),collect_shift W hcov (by simpa using ho), ?_, ?_⟩
    · exact (upload_budget hk hn htn hs A ha).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    · exact answer_budget hk hnk ht htn
  · refine ⟨1,0,singleGroup n,smallCoeff n,small_shift n,?_,?_⟩
    · have he : 2^n ≤ C := (Nat.pow_le_pow_right (by decide : 0 < 2)
          (Nat.le_of_not_ge hnk)).trans (Nat.le_add_left _ _)
      have he' : C ≤ C*n := by
        simpa only [mul_one] using Nat.mul_le_mul_left C (show 1 ≤ n from hn)
      simpa [singleGroup] using he.trans he'
    · simpa using (show 1 ≤ 2^n from Nat.two_pow_pos n)

theorem design_family (D : Designs) : ShiftFamily := by
  intro k hk
  obtain ⟨d,hD⟩ := D (threshold k) (threshold_large hk)
  let C := 5*2^d + 2^(threshold k)
  have h1 : 1 ≤ C := (show 1 ≤ 2^(threshold k) from Nat.two_pow_pos _).trans
      (Nat.le_add_left _ _)
  refine ⟨C,h1,?_⟩
  intro n hn
  obtain ⟨s,b,A,F,hF,hq,hb⟩ := design_at hk hD n hn
  refine ⟨s,b,A,F,hF,hq,hb.trans ?_⟩
  simpa only [one_mul] using Nat.mul_le_mul_right (2^n) h1

/-- One theorem for all d+2 server counts and all positive inverse exponents. -/
theorem short_from_designs (D : Designs) (d : ℕ) : Short d :=
  from_shift_family (design_family D) d

end LiftPIR
