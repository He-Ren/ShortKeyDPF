import ShiftDelta

/-!
Finite linear system for preprocessing the shift polynomial.
Coordinates are indexed by a group subset S and one legal label for
each group. The resulting table has at most 2^q bits for q query bits.
The same restricted sum can be used for coefficient extraction.
-/
namespace ShiftPIR
namespace Sparse
open Finset

variable {X I : Type} [DecidableEq X] [Fintype I] [DecidableEq I]
variable {H : I → Finset X}

def legal (H : I → Finset X) : Finset (I → Finset X) :=
  Fintype.piFinset fun i => (H i).powerset

abbrev Assignment (H : I → Finset X) := ↥(legal H)

omit [DecidableEq X] in
theorem mem_legal (U : I → Finset X) : U ∈ legal H ↔ ∀ i, U i ⊆ H i := by
  simp [legal, Fintype.mem_piFinset]

omit [DecidableEq X] in
theorem cut_legal (R : Finset I) (U : Assignment H) : restrict R U.1 ∈ legal H := by
  apply (mem_legal _).mpr
  intro i
  by_cases h : i ∈ R
  · rw [restrict, if_pos h]
    exact (mem_legal _).mp U.2 i
  · simp [restrict, h]

/-- A linear system over the binary field. The forbidden entries are
determined by H before solving for any table coordinates. -/
structure System (H : I → Finset X) where
  μ : Finset I → Assignment H → Bit
  base : ∀ U, μ ∅ U = if U.1 = (fun _ => ∅) then 1 else 0
  forbid : ∀ (S : Finset I) (U : Assignment H), ¬ ((↑S : Set I).PairwiseDisjoint U.1 ∧
      (S.biUnion H \ S.biUnion U.1).card ≤ S.card - 1) → μ S U = 0
  restrict_eq : ∀ (S R : Finset I), R ⊆ S → ∀ V : Assignment H,
    (∑ U : Assignment H, if restrict R U.1 = V.1 then μ S U else 0) = μ R V

variable [Fintype X]

omit [DecidableEq X] in
theorem shrink (f : (I → Finset X) → Bit) (hz : ∀ U, U ∉ legal H → f U = 0) :
    ∑ U, f U = ∑ U : Assignment H, f U.1 := by
  rw [← sum_subset (subset_univ (legal H)) (fun U _ => hz U)]
  exact sum_subtype (legal H) (fun _ => Iff.rfl) f

def compress (W : Witness H) : System H where
  μ S U := W.μ S U.1
  base U := W.empty U.1
  forbid S U hn := by
    by_contra hm
    exact hn ⟨W.disjoint S U.1 hm, W.missing S U.1 hm⟩
  restrict_eq S R h V := by
    have hw := W.project S R h V.1
    rw [sum_filter] at hw
    rw [← hw]
    symm
    apply shrink
    intro U hn
    have h0 : W.μ S U = 0 := by
      by_contra hm
      exact hn ((mem_legal _).mpr (W.legal S U hm))
    simp [h0]

def extend (A : System H) (S : Finset I) (U : I → Finset X) : Bit :=
  if h : U ∈ legal H then A.μ S ⟨U,h⟩ else 0

omit [Fintype X] in
theorem live (A : System H) (S : Finset I) (U : I → Finset X) (hu : extend A S U ≠ 0) :
    U ∈ legal H := by
  by_contra hn
  exact hu (dif_neg hn)

omit [Fintype X] in
theorem allowed (A : System H) (S : Finset I) (U : I → Finset X) (hu : extend A S U ≠ 0) :
    (↑S : Set I).PairwiseDisjoint U ∧ (S.biUnion H \ S.biUnion U).card ≤ S.card - 1 := by
  have h := live A S U hu
  by_contra hn
  exact hu ((dif_pos h).trans (A.forbid S ⟨U,h⟩ hn))

def expand (A : System H) : Witness H where
  μ := extend A
  empty U := by
    unfold extend
    split
    · exact A.base _
    next hn =>
      rw [if_neg]
      intro he
      apply hn
      rw [he, mem_legal]
      exact fun _ => empty_subset _
  legal S U hu := (mem_legal _).mp (live A S U hu)
  disjoint S U hu := (allowed A S U hu).1
  missing S U hu := (allowed A S U hu).2
  project S R h V := by
    rw [sum_filter, shrink (H := H)]
    · by_cases hv : V ∈ legal H
      · rw [extend, dif_pos hv, ← A.restrict_eq S R h ⟨V,hv⟩]
        apply sum_congr rfl
        intro U _
        rw [extend, dif_pos U.2]
      · rw [extend, dif_neg hv]
        apply sum_eq_zero
        intro U _
        apply if_neg
        intro e
        exact hv (e ▸ cut_legal R U)
    · intro U hn
      simp [extend, hn]

/-- Coefficients use just the coordinates of one solution. -/
def coeff (A : System H) (b : ℕ) : Coeff H b :=
  fun y J => ∑ S, ∑ U : Assignment H, if J.1 = residual S U.1
    then majorityCoeff S * A.μ S U * (∏ i ∈ S, readLabel y i (U.1 i)) else 0

theorem same (A : System H) (b : ℕ) : collect (expand A) b = coeff A b := by
  funext y J
  apply sum_congr rfl
  intro S _
  rw [shrink (H := H)]
  · apply sum_congr rfl
    intro U _
    simp only [expand, extend, dif_pos U.2]
  · intro U hn
    simp [expand, extend, hn]

theorem shift (A : System H) {b : ℕ} (h : Coverage H b) (odd : Odd (Fintype.card I)) :
    hasShift (coeff A b) := by
  rw [← same]
  exact collect_shift _ h odd

omit [DecidableEq X] [Fintype X] in
theorem count (H : I → Finset X) :
    Fintype.card (Finset I × Assignment H) =
      2 ^ (Fintype.card I + ∑ i, (H i).card) := by
  rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_coe, legal,
    Fintype.card_piFinset, Nat.pow_add]
  simp only [card_powerset, prod_pow_eq_pow_sum]

theorem unknowns (H : I → Finset X) :
    Fintype.card (Finset I × Assignment H) ≤ 2 ^ Fintype.card (Label H) := by
  rw [count, query_bits]
  apply Nat.pow_le_pow_right (by decide)
  have h := sum_le_sum (s := (univ : Finset I))
    (f := fun i => 1 + (H i).card) (g := fun i => 2 ^ (H i).card)
    (fun i _ => by dsimp only; rw [Nat.add_comm]; exact Nat.lt_two_pow_self)
  simpa [sum_add_distrib] using h

theorem projection_rows (H : I → Finset X) :
    Fintype.card (Finset I × Finset I × Assignment H) ≤
      2 ^ (Fintype.card I + Fintype.card (Label H)) := by
  rw [Fintype.card_prod, Fintype.card_finset, Nat.pow_add]
  exact Nat.mul_le_mul_left _ (unknowns H)

end Sparse
end ShiftPIR
