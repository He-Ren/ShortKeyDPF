import ShiftSparse
import Parity

/-!
Direct recovery of the parity table by upper zeta inversion over the
binary field. Each required upper-cone bit asks whether a finite system
of strict rational difference constraints is feasible.
-/
noncomputable section
namespace Cells
open Finset ShiftPIR ShiftPIR.Sparse
open scoped Classical

theorem indic (p : Prop) [Decidable p] : ind p = if p then 1 else 0 := by
  by_cases h : p <;> simp [ind,h]

variable {X I : Type} [Fintype X] [DecidableEq X]

/-- An interval of the Boolean lattice has odd size precisely on the diagonal. -/
theorem interval_parity (A B : Finset X) :
    (∑ V : Finset X, ind (A ⊆ V ∧ V ⊆ B)) = ind (A = B) := by
  by_cases h : A ⊆ B
  · simp_rw [indic]
    rw [← sum_filter]
    calc
      _ = ∑ _ ∈ (B \ A).powerset, (1 : Bit) := by
        apply sum_bij (fun V _ => V \ A)
        · intro V hv
          exact mem_powerset.mpr (sdiff_subset_sdiff (mem_filter.mp hv).2.2 (Subset.refl _))
        · intro V hv W hw e
          exact (union_sdiff_of_subset (mem_filter.mp hv).2.1).symm.trans
            ((congrArg (A ∪ ·) e).trans (union_sdiff_of_subset (mem_filter.mp hw).2.1))
        · intro V hv
          have v := mem_powerset.mp hv
          refine ⟨A ∪ V,mem_filter.mpr ⟨mem_univ _,subset_union_left,
            union_subset h (v.trans sdiff_subset)⟩,?_⟩
          ext p
          simp only [mem_sdiff,mem_union]
          exact ⟨fun hp => hp.1.resolve_left hp.2,fun hp => ⟨Or.inr hp,(mem_sdiff.mp (v hp)).2⟩⟩
        · intros
          rfl
      _ = _ := by
        rw [parity_powerset]
        have he : B \ A = ∅ ↔ A = B :=
          ⟨fun hu => Subset.antisymm h (sdiff_eq_empty_iff_subset.mp hu),fun e => by simp [e]⟩
        simp [he]
  · have ha : A ≠ B := fun e => h (e ▸ Subset.refl _)
    rw [ind, if_neg ha]
    apply sum_eq_zero
    intro V _
    unfold ind
    exact if_neg (fun hw => h (hw.1.trans hw.2))

variable [Fintype I] [DecidableEq I]

theorem box_parity (A B : I → Finset X) :
    (∑ V : I → Finset X, ind (A ≤ V ∧ V ≤ B)) = ind (A = B) := by
  calc
    _ = ∑ V : I → Finset X, ∏ i, ind (A i ⊆ V i ∧ V i ⊆ B i) := by
      apply sum_congr rfl
      intro V _
      simp_rw [indic]
      rw [Fintype.prod_boole]
      have he : (A ≤ V ∧ V ≤ B) ↔ ∀ i, A i ⊆ V i ∧ V i ⊆ B i :=
        ⟨fun e i => ⟨e.1 i,e.2 i⟩, fun e => ⟨fun i => (e i).1,fun i => (e i).2⟩⟩
      simp [he]
    _ = _ := by
      rw [← Fintype.prod_sum (fun i V => ind (A i ⊆ V ∧ V ⊆ B i))]
      simp_rw [interval_parity]
      simp_rw [indic]
      rw [Fintype.prod_boole]
      simp [funext_iff]

theorem invert {D : Type} (l : List D) (f : D → I → Finset X) (A : I → Finset X) :
    hist l f A = ∑ V : I → Finset X, ind (A ≤ V) * mass l (fun x => V ≤ f x) := by
  induction l with
  | nil => simp [hist,mass]
  | cons z l ih =>
    unfold hist mass at *
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib,ih]
    congr 1
    rw [show f z = A ↔ A = f z from eq_comm, ← box_parity]
    apply sum_congr rfl
    intro V _
    by_cases h : A ≤ V <;> simp [ind,h]

variable (H : I → Finset X) (b : I → X → ℚ)

def Prescribed (S : Finset I) (V : I → Finset X) : Prop :=
  ∃ x : I → ℚ, ∀ i, ∀ p ∈ V i, p ∈ H i ∧ i ∈ S ∧
    ∀ j ∈ S, p ∈ H j → j ≠ i → x j - x i < b i p - b j p

omit [Fintype X] in
theorem prescribed_iff (S : Finset I) (V : I → Finset X) :
    Prescribed H b S V ↔ ∃ x, V ≤ winners H b S x := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,fun i p hp => ?_⟩
    obtain ⟨ph,hi,w⟩ := h i p hp
    refine mem_filter.mpr ⟨ph,hi,?_⟩
    intro j hj pj hj'
    have e := w j hj pj hj'
    simp only [race]
    linarith
  · rintro ⟨x,h⟩
    refine ⟨x,fun i p hp => ?_⟩
    obtain ⟨ph,hi,w⟩ := mem_filter.mp (h i hp)
    refine ⟨ph,hi,?_⟩
    intro j hj pj hj'
    have e := w j hj pj hj'
    simp only [race] at e
    linarith

def direct (S : Finset I) (A : I → Finset X) : Bit :=
  ∑ V : Assignment H, ind (A ≤ V.1) * ind (Prescribed H b S V.1)

theorem direct_eq {l : List (I → ℚ)} (ok : Certified b l)
    (S : Finset I) (A : I → Finset X) :
    direct H b S A = hist l (winners H b S) A := by
  rw [invert, shrink (H := H)]
  · apply sum_congr rfl
    intro V _
    have h := ok _ (forced H b S S V.1) (fun x y e => by
      rw [same H b e S]
      exact id)
    simp only [diag] at h
    rw [h, prescribed_iff]
  · intro V hv
    have he (x : I → ℚ) : ¬V ≤ winners H b S x := by
      intro h
      exact hv ((mem_legal _).mpr (fun i => (h i).trans (filter_subset _ _)))
    simp [mass,ind,he]

/-- No cell enumeration is needed to specify or compute the table. -/
theorem direct_witness (h : FewTies b) :
    ∃ W : Witness H, W.μ = direct H b := by
  obtain ⟨l,cells⟩ := sample (tests b)
  obtain ⟨W,e⟩ := witness_from H b h l cells
  refine ⟨W,?_⟩
  rw [e]
  funext S U
  exact (direct_eq H b cells S U).symm

theorem direct_system (h : FewTies b) :
    ∃ T : Sparse.System H, ∀ S U, T.μ S U = direct H b S U.1 := by
  obtain ⟨W,e⟩ := direct_witness H b h
  refine ⟨compress W,?_⟩
  intro S U
  exact congrFun (congrFun e S) U.1

/-- Formula using exclusively the feasibility bits for prescribed wins. -/
def directCoeff (k : ℕ) : Coeff H k :=
  fun y J => ∑ S, ∑ U : Assignment H, if J.1 = residual S U.1
    then majorityCoeff S * direct H b S U.1 * (∏ i ∈ S, readLabel y i (U.1 i)) else 0

theorem direct_shift (rank : I × X → ℕ) (inj : Function.Injective rank)
    {k : ℕ} (cov : Coverage H k) (odd : Odd (Fintype.card I)) :
    hasShift (directCoeff H (rankedOffsets rank) k) := by
  obtain ⟨T,ht⟩ := direct_system H (rankedOffsets rank) (ranked_bound rank inj)
  have eq : directCoeff H (rankedOffsets rank) k = Sparse.coeff T k := by
    funext y J
    simp only [directCoeff, Sparse.coeff, ht]
  rw [eq]
  exact Sparse.shift T cov odd

theorem direct_pir (rank : I × X → ℕ) (inj : Function.Injective rank)
    {k : ℕ} (cov : Coverage H k) (odd : Odd (Fintype.card I))
    (D : Word X → Bit) (a : Word X) (q : Query H) :
    let F := directCoeff H (rankedOffsets rank) k
    decode (answer F D q) a + decode (answer F D (q + ShiftPIR.shift H a)) a = D a :=
  pir_correct _ (direct_shift H rank inj cov odd) D a q

end Cells
