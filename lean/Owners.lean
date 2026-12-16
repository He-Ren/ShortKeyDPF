import Cells

/-! Computing projections by conditioning on prescribed winners, rather than
projecting cells. An upper-cone event is exactly a system of strict inequalities. -/
noncomputable section
namespace Cells
open Finset ShiftPIR
open scoped Classical
variable {A D : Type}

def hist (l : List A) (f : A → D) (v : D) : Bit := mass l fun x => f x = v

theorem mass_of_hist [Fintype D] (l : List A) (f : A → D) (P : D → Prop)
    [DecidablePred P] : ∑ v ∈ univ.filter P, hist l f v = mass l (fun a => P (f a)) := by
  induction l with
  | nil => simp [hist,mass]
  | cons a l ih =>
    unfold hist mass at *
    simp only [List.map_cons,List.sum_cons,sum_add_distrib, ih]
    congr 1
    simp [ind,eq_comm]

theorem hist_ext [Fintype D] [PartialOrder D] (l : List A) (f g : A → D)
    (h : ∀ u, mass l (fun x => u ≤ f x) = mass l (fun x => u ≤ g x)) (v : D) :
    hist l f v = hist l g v := by
  induction v using WellFoundedGT.induction with
  | ind v ih =>
    let S := univ.filter (fun t => v ≤ t)
    have hv : v ∈ S := by simp [S]
    have e : ∑ u ∈ S, hist l f u = ∑ u ∈ S, hist l g u := by
      unfold S
      rw [mass_of_hist,mass_of_hist,h]
    rw [← sum_erase_add S _ hv,← sum_erase_add S (hist l g) hv] at e
    have e' : ∑ u ∈ S.erase v, hist l f u = ∑ u ∈ S.erase v, hist l g u := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨ne,hi⟩ := mem_erase.mp hi
      exact ih i (lt_of_le_of_ne (mem_filter.mp hi).2 (Ne.symm ne))
    rw [e'] at e
    exact add_left_cancel e

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    (H : I → Finset X) (b : I → X → ℚ)

def race (p : X) (i j : I) : Plane I where
  val x := x j + b j p - (x i + b i p)
  affine _ _ _ := by simp only [mix]; ring

def winners (S : Finset I) (x : I → ℚ) (i : I) : Finset X :=
  (H i).filter fun p => i ∈ S ∧ ∀ j ∈ S, p ∈ H j → j ≠ i → (race b p i j).val x < 0

def tests : List (Plane I) :=
  (univ : Finset (X × I × I)).toList.map fun t => race b t.1 t.2.1 t.2.2

theorem same {x y : I → ℚ}
    (h : ∀ f ∈ tests b, f.val x < 0 ↔ f.val y < 0) (S : Finset I) :
    winners H b S x = winners H b S y := by
  have eq (p : X) (i j : I) : (race b p i j).val x < 0 ↔ (race b p i j).val y < 0 := by
    apply h
    exact List.mem_map.mpr ⟨(p,i,j),by simp,rfl⟩
  funext i
  ext p
  simp only [winners,mem_filter,eq]

omit [Fintype I] [DecidableEq I] in
theorem goodImp {P : (I → ℚ) → Prop} (a : Prop) (g : Good P) :
    Good (fun x => a → P x) := by
  by_cases e : a
  · simpa [e] using g
  · simpa [e] using (goodTrue (I:=I))

theorem forced (R S : Finset I) (U : I → Finset X) :
    Good (fun x => U ≤ ShiftPIR.restrict R (winners H b S x)) := by
  change Good (fun x => ∀ i, ∀ ⦃p⦄, p ∈ U i → p ∈ ShiftPIR.restrict R (winners H b S x) i)
  apply goodAll
  intro i
  apply goodAll
  intro p
  apply goodImp
  by_cases hr : i ∈ R
  · by_cases h : p ∈ H i ∧ i ∈ S
    · simp only [ShiftPIR.restrict,if_pos hr,winners,mem_filter,h.1,h.2,true_and]
      apply goodAll
      intro j
      exact goodImp _ (goodImp _ (goodImp _ (lower _)))
    · intro x _ hx
      simp [ShiftPIR.restrict,hr,winners] at hx
      exact (h ⟨hx.1,hx.2.1⟩).elim
  · intro x _ hx
    simp [ShiftPIR.restrict,hr] at hx

omit [Fintype X] in
theorem diag (S : Finset I) (x : I → ℚ) : ShiftPIR.restrict S (winners H b S x) = winners H b S x := by
  funext i
  by_cases e : i ∈ S <;> simp [ShiftPIR.restrict,e,winners]

theorem feasible {R S : Finset I} (h : R ⊆ S) (U : I → Finset X) :
    (∃ x, U ≤ ShiftPIR.restrict R (winners H b S x)) ↔ ∃ x, U ≤ winners H b R x := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x, fun i p hp => ?_⟩
    have hi := hx i hp
    by_cases ir : i ∈ R
    · simp only [ShiftPIR.restrict,if_pos ir,winners,mem_filter] at hi
      exact mem_filter.mpr ⟨hi.1,ir,fun j hj => hi.2.2 j (h hj)⟩
    · simp [ShiftPIR.restrict,ir] at hi
  · rintro ⟨x,hx⟩
    let F : I × I × X → ℚ := fun t => b t.1 t.2.2 - (x t.2.1 + b t.2.1 t.2.2)
    let M := 1 + ∑ t, |F t|
    have bound (j i : I) (p : X) : F (j,i,p) < M := by
      have le : |F (j,i,p)| ≤ ∑ t, |F t| :=
        single_le_sum (f:=fun t => |F t|) (fun _ _ => abs_nonneg _) (mem_univ _)
      unfold M
      linarith [le_abs_self (F (j,i,p))]
    let y : I → ℚ := fun i => if i ∈ R then x i else -M
    refine ⟨y, fun i p hp => ?_⟩
    obtain ⟨ph,ir,hwin⟩ := mem_filter.mp (hx i hp)
    simp only [ShiftPIR.restrict,if_pos ir,winners,mem_filter]
    refine ⟨ph,h ir, fun j _ pj ne => ?_⟩
    by_cases jr : j ∈ R
    · simpa only [race,y,if_pos ir,if_pos jr] using hwin j jr pj ne
    · have z := bound j i p
      simp only [F] at z
      simp only [race,y,if_pos ir,if_neg jr]
      linarith
end Cells
