import ShiftWitness
import ShiftMajority

/-! From parity witnesses to the shift polynomial and bounded-degree PIR. -/
namespace ShiftPIR
open Finset

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
variable {H : I → Finset X} {b : ℕ}

/-- The variables not covered by the current assignment. -/
def residual (S : Finset I) (U : I → Finset X) : Finset X :=
  univ \ S.biUnion U

theorem residual_degree (W : Witness H) (cov : Coverage H b)
    (S : Finset I) (U : I → Finset X)
    (hs : majorityCoeff S ≠ 0) (hu : W.μ S U ≠ 0) :
    (residual S U).card ≤ b := by
  have h := cov S (majority_support hs)
  have hm := W.missing S U hu
  have hsub : S.biUnion U ⊆ S.biUnion H := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨i, hi, W.legal S U hu i hpi⟩
  have e0 := card_sdiff_add_card_eq_card (subset_univ (S.biUnion H))
  have e1 := card_sdiff_add_card_eq_card (subset_univ (S.biUnion U))
  have e2 := card_sdiff_add_card_eq_card hsub
  unfold residual
  omega

omit [Fintype I] in
theorem residual_shift (z : Word X) {S R : Finset I} (h : R ⊆ S)
    {U : I → Finset X} (hd : (↑S : Set I).PairwiseDisjoint U) :
    mono z (residual S U) * (∏ i ∈ S \ R, mono z (U i)) = mono z (residual R U) := by
  have hd' : (↑(S \ R) : Set I).PairwiseDisjoint U :=
    hd.subset (fun _ h' => (mem_sdiff.mp h').1)
  have hd'' : Disjoint (residual S U) ((S \ R).biUnion U) := by
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp'
    exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨i, (mem_sdiff.mp hi).1, hpi⟩)
  have eq : residual S U ∪ (S \ R).biUnion U = residual R U := by
    ext p
    rw [mem_union]
    constructor
    · intro h0
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hp
      obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
      rcases h0 with h0 | h0
      · exact (mem_sdiff.mp h0).2 (mem_biUnion.mpr ⟨i, h hi, hpi⟩)
      obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp h0
      have e := hd.elim (h hi) (mem_sdiff.mp hj).1
        (fun hdij => disjoint_left.mp hdij hpi hpj)
      exact (mem_sdiff.mp hj).2 (e ▸ hi)
    · intro hp
      by_cases hp' : p ∈ S.biUnion U
      · obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp'
        exact Or.inr (mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨hi,
          fun hi' => (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨i, hi', hpi⟩)⟩, hpi⟩)
      · exact Or.inl (mem_sdiff.mpr ⟨mem_univ _, hp'⟩)
  unfold mono
  rw [← prod_biUnion hd', ← prod_union hd'', eq]

def term (z : Word X) (y : Query H) (S : Finset I) (U : I → Finset X) : Bit :=
  mono z (residual S U) * ∏ i ∈ S, readLabel y i (U i)

def groupPoly (W : Witness H) (z : Word X) (y : Query H) (S : Finset I) : Bit :=
  ∑ U, W.μ S U * term z y S U

omit [Fintype I] in
theorem term_restrict (z : Word X) (y : Query H) (R : Finset I) (U : I → Finset X) :
    term z y R (restrict R U) = term z y R U := by
  have he : R.biUnion (restrict R U) = R.biUnion U := by
    apply biUnion_congr rfl
    intro i hi
    simp [restrict, hi]
  unfold term residual
  rw [he]
  congr 1
  apply prod_congr rfl
  intro i hi
  simp [restrict, hi]

theorem term_shift (W : Witness H) (z : Word X) (y : Query H) (S : Finset I)
    (U : I → Finset X) (hu : W.μ S U ≠ 0) :
    term z (y + shift H z) S U = ∑ R ∈ S.powerset, term z y R U := by
  have h (i : I) :
      readLabel (y + shift H z) i (U i) = readLabel y i (U i) + mono z (U i) := by
    simp only [readLabel, dif_pos (W.legal S U hu i), Pi.add_apply, shift]
  simp only [term, h]
  rw [prod_add, mul_sum]
  apply sum_congr rfl
  intro R hR
  rw [← residual_shift z (mem_powerset.mp hR) (W.disjoint S U hu)]
  ring

theorem project_term (W : Witness H) (z : Word X) (y : Query H) {S R : Finset I}
    (hR : R ⊆ S) :
    ∑ U, W.μ S U * term z y R U = groupPoly W z y R := by
  rw [← sum_fiberwise univ (restrict R)]
  unfold groupPoly
  apply sum_congr rfl
  intro V _
  rw [← W.project S R hR V, sum_mul]
  apply sum_congr rfl
  intro U hu
  rw [← (mem_filter.mp hu).2, term_restrict]

theorem group_shift (W : Witness H) (z : Word X) (y : Query H) (S : Finset I) :
    groupPoly W z (y + shift H z) S = ∑ R ∈ S.powerset, groupPoly W z y R := by
  calc
    _ = ∑ U, ∑ R ∈ S.powerset, W.μ S U * term z y R U := by
      unfold groupPoly
      apply sum_congr rfl
      intro U _
      rw [← mul_sum]
      by_cases hu : W.μ S U = 0
      · rw [hu, zero_mul, zero_mul]
      · rw [term_shift W z y S U hu]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro R hR
      exact project_term W z y (mem_powerset.mp hR)

theorem group_empty (W : Witness H) (z : Word X) (y : Query H) :
    groupPoly W z y ∅ = mono z univ := by
  simp [groupPoly, W.empty, ite_mul, term, residual]

def shiftedPolynomial (W : Witness H) (z : Word X) (y : Query H) : Bit :=
  ∑ S, majorityCoeff S * groupPoly W z y S

theorem shift_identity (W : Witness H) (odd : Odd (Fintype.card I)) (z : Word X)
    (y : Query H) :
    shiftedPolynomial W z (y + shift H z) + shiftedPolynomial W z y = mono z univ := by
  unfold shiftedPolynomial
  rw [← sum_add_distrib]
  simp_rw [← mul_add, group_shift W z y]
  rw [majority_delta odd, group_empty]

/-- Explicit bounded-degree coefficients, extracted by collecting terms. -/
def collect (W : Witness H) (b : ℕ) : Coeff H b :=
  fun y J => ∑ S, ∑ U, if J.1 = residual S U
    then majorityCoeff S * W.μ S U * (∏ i ∈ S, readLabel y i (U i)) else 0

theorem collect_correct (W : Witness H) (cov : Coverage H b) (z : Word X) (y : Query H) :
    decode (collect W b y) z = shiftedPolynomial W z y := by
  unfold decode collect shiftedPolynomial groupPoly
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  by_cases hs : majorityCoeff S = 0
  · simp [hs]
  by_cases hu : W.μ S U = 0
  · simp [hu]
  let J : Small X b := ⟨residual S U, residual_degree W cov S U hs hu⟩
  rw [sum_eq_single J]
  · simp only [J, if_true, term]
    ring
  · intro K _ hne
    rw [if_neg (show K.1 ≠ residual S U from fun e => hne (Subtype.ext e)), zero_mul]
  · exact fun h => (h (mem_univ J)).elim

theorem collect_shift (W : Witness H) (cov : Coverage H b) (odd : Odd (Fintype.card I)) :
    hasShift (collect W b) := by
  intro z y
  rw [collect_correct W cov, collect_correct W cov, shift_identity W odd]

theorem witness_pir (W : Witness H) (cov : Coverage H b) (odd : Odd (Fintype.card I))
    (D : Word X → Bit) (a : Word X) (q : Query H) :
    decode (answer (collect W b) D q) a +
      decode (answer (collect W b) D (q + shift H a)) a = D a :=
  pir_correct _ (collect_shift W cov odd) D a q

end ShiftPIR
