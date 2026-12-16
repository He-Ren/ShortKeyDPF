import Owners
import TieBound

noncomputable section
namespace Cells
open Finset ShiftPIR
open scoped Classical

theorem supported {A D : Type} (l : List A) (f : A → D) (v : D)
    (h : hist l f v ≠ 0) : ∃ x, f x = v := by
  by_contra he
  push_neg at he
  simp [hist,mass,ind,he] at h

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def Certified (b : I → X → ℚ) (l : List (I → ℚ)) : Prop :=
  ∀ P, Good P →
    (∀ x y, (∀ f ∈ tests b, f.val x < 0 ↔ f.val y < 0) → P x → P y) →
    mass l P = ind (∃ x, P x)

def FewTies (b : I → X → ℚ) : Prop :=
  ∀ (r : I → ℚ) (S : Finset I) (T : Finset X),
    (∀ p ∈ T, ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ r i + b i p = r j + b j p) → T.card ≤ S.card - 1

theorem witness_from (H : I → Finset X) (b : I → X → ℚ) (tie : FewTies b)
    (l : List (I → ℚ)) (cells : Certified b l) :
    ∃ W : Witness H, W.μ = fun S => hist l (winners H b S) := by
  refine ⟨⟨fun S => hist l (winners H b S), ?_, ?_, ?_, ?_, ?_⟩,rfl⟩
  · intro U
    have he : winners H b ∅ = fun _ _ => ∅ := by
      funext x i
      simp [winners]
    dsimp only
    rw [he]
    have z := cells (fun _ => (fun _ : I => (∅ : Finset X)) = U)
        (by by_cases h : (fun _ : I => (∅ : Finset X)) = U
            · simpa [h] using (goodTrue (I:=I))
            · intro x _ hx; exact (h hx).elim) (fun _ _ _ => id)
    unfold hist
    rw [z]
    simp [ind,eq_comm]
  · intro S U h i
    obtain ⟨x,rfl⟩ := supported _ _ _ h
    exact filter_subset _ _
  · intro S U h
    obtain ⟨x,rfl⟩ := supported _ _ _ h
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨ip,_,a⟩ := mem_filter.mp hp
    obtain ⟨jp,_,c⟩ := mem_filter.mp hp'
    have u := a j hj jp ne.symm
    have v := c i hi ip ne
    simp only [race] at u v
    linarith
  · intro S U h
    obtain ⟨x,rfl⟩ := supported _ _ _ h
    apply tie x
    intro p hp
    obtain ⟨hp,hw⟩ := mem_sdiff.mp hp
    obtain ⟨a,ha,pa⟩ := mem_biUnion.mp hp
    obtain ⟨i,hi,hmax⟩ := exists_max_image (S.filter fun i => p ∈ H i)
      (fun i => x i + b i p) ⟨a,mem_filter.mpr ⟨ha,pa⟩⟩
    obtain ⟨hi,pi⟩ := mem_filter.mp hi
    apply Classical.byContradiction
    intro hn
    apply hw
    refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨pi,hi,?_⟩⟩
    intro j hj pj ne
    exact sub_neg.mpr (lt_of_le_of_ne (hmax j (mem_filter.mpr ⟨hj,pj⟩))
      fun he => hn ⟨j,hj,i,hi,ne,he⟩)
  · intro S R h V
    rw [mass_of_hist]
    change hist l (fun x => ShiftPIR.restrict R (winners H b S x)) V = _
    apply hist_ext
    intro u
    have good (T : Finset I) := cells _ (forced H b R T u)
      (fun x y e => by rw [same H b e T]; exact id)
    have a := good S
    have c := good R
    simp only [diag] at c
    rw [a,c,propext (feasible H b h u)]

theorem witness (H : I → Finset X) : Nonempty (Witness H) := by
  obtain ⟨b,tie⟩ := ShiftPIR.offsets I X
  obtain ⟨l,cells⟩ := sample (tests b)
  obtain ⟨W,_⟩ := witness_from H b tie l cells
  exact ⟨W⟩

end Cells
