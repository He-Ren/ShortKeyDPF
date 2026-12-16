import ShiftCone

/-!
Bellman–Ford for strict integral difference constraints over the rationals.
After rescaling by one more than the number of vertices, a strict drop at
round k requires a chain visiting at least k+1 distinct vertices.
-/
namespace Cells
namespace BF
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Edges (I : Type) := Finset (I × I × ℤ)

def scale (I : Type) [Fintype I] : ℤ := Fintype.card I + 1

variable (E : Edges I)

def incoming (d : I → ℤ) (i : I) : Finset ℤ :=
  ((E.filter fun e => e.2.1 = i).image
    fun e => d e.1 + scale I * e.2.2 - 1)

def step (d : I → ℤ) (i : I) : ℤ :=
  (insert (d i) (incoming E d i)).min' (insert_nonempty _ _)

def dist : ℕ → I → ℤ
  | 0 => fun _ => 0
  | k+1 => step E (dist k)

theorem mono (k : ℕ) (i : I) : dist E (k+1) i ≤ dist E k i :=
  min'_le _ _ (mem_insert_self _ _)

theorem relax (k : ℕ) {j i : I} {c : ℤ} (h : (j,i,c) ∈ E) :
    dist E (k+1) i ≤ dist E k j + scale I * c - 1 :=
  by
    rw [dist,step]
    apply min'_le
    rw [mem_insert]
    right
    apply mem_image.mpr
    exact ⟨(j,i,c),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem previous {k : ℕ} {i : I} (h : dist E (k+1) i < dist E k i) :
    ∃ j c, (j,i,c) ∈ E ∧ dist E (k+1) i = dist E k j + scale I * c - 1 := by
  have hm : dist E (k+1) i ∈ insert (dist E k i) (incoming E (dist E k) i) :=
    min'_mem _ (insert_nonempty _ _)
  obtain ⟨⟨j,d,c⟩,he,hc⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left h.ne)
  obtain ⟨hh,hd⟩ : (j,d,c) ∈ E ∧ d = i := mem_filter.mp he
  subst d
  exact ⟨j,c,hh,hc.symm⟩

def Feasible : Prop := ∃ x : I → ℚ, ∀ e ∈ E, x e.2.1 - x e.1 < e.2.2

theorem chain (x : I → ℚ) (hx : ∀ e ∈ E, x e.2.1 - x e.1 < e.2.2)
    (k : ℕ) (hk : k ≤ Fintype.card I + 1) (i : I)
    (drop : ∀ r, k = r+1 → dist E k i < dist E r i) :
    ∃ z : ℤ, dist E k i = scale I * z - k ∧
      ∃ S : Finset I, S.card = k+1 ∧
        ∀ j ∈ S, ∃ y : ℤ, dist E k j ≤ scale I * y ∧ (y : ℚ) - x j ≤ z - x i := by
  induction k generalizing i with
  | zero =>
    refine ⟨0,by simp [dist],{i},by simp,?_⟩
    intro j hj
    obtain rfl := mem_singleton.mp hj
    exact ⟨0,by simp [dist],le_rfl⟩
  | succ k ih =>
    have lt := drop k rfl
    obtain ⟨j,c,edge,eq⟩ := previous E lt
    have prior : ∀ r, k = r+1 → dist E k j < dist E r j := by
      intro r hr
      subst k
      have h := relax E r edge
      omega
    obtain ⟨z,eqj,S,hS,hs⟩ := ih (by omega) j prior
    have eqi : dist E (k+1) i = scale I * (z+c) - ↑(k+1 : ℕ) := by
      rw [eq,eqj,Nat.cast_add,Nat.cast_one]
      ring
    have hstrict : (z : ℚ) - x j < ↑(z+c) - x i := by
      have h : x i - x j < (c : ℚ) := hx (j,i,c) edge
      rw [Int.cast_add]
      linarith
    have fresh : i ∉ S := by
      intro hi
      obtain ⟨y,hy,hy'⟩ := hs i hi
      have ly : (y : ℚ) < ↑(z+c) := by linarith
      have y1 : y+1 ≤ z+c := Int.cast_lt.mp ly
      have hsc : 0 ≤ scale I := by unfold scale; omega
      have gap := mul_le_mul_of_nonneg_left y1 hsc
      rw [mul_add,mul_one] at gap
      have hbound : ↑(k+1 : ℕ) ≤ scale I := by unfold scale; omega
      omega
    refine ⟨z+c,eqi,insert i S,by rw [card_insert_of_not_mem fresh,hS],?_⟩
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨z+c,by omega,le_rfl⟩
    obtain ⟨y,hy,hy'⟩ := hs v hv
    exact ⟨y,(mono E k v).trans hy,hy'.trans hstrict.le⟩

def accepts : Bool :=
  decide (∀ e ∈ E, dist E (Fintype.card I) e.2.1 ≤
    dist E (Fintype.card I) e.1 + scale I * e.2.2 - 1)

theorem correct : accepts E = true ↔ Feasible E := by
  rw [accepts,decide_eq_true_eq]
  constructor
  · intro ok
    let d := dist E (Fintype.card I)
    refine ⟨fun i => (d i : ℚ) / scale I,?_⟩
    intro e he
    have h := ok e he
    have pos : 0 < scale I := by unfold scale; omega
    have gap : d e.2.1 - d e.1 < e.2.2 * scale I := by
      rw [mul_comm]
      unfold d
      omega
    rw [← sub_div,div_lt_iff₀ (Int.cast_pos.mpr pos),← Int.cast_sub,← Int.cast_mul]
    exact Int.cast_lt.mpr gap
  · rintro ⟨x,hx⟩ ⟨j,i,c⟩ he
    have lower : dist E (Fintype.card I) i ≤ dist E (Fintype.card I+1) i := by
      by_contra! lt
      obtain ⟨_,_,S,hS,_⟩ := chain E x hx (Fintype.card I+1) le_rfl i
        (by intro r hr; obtain rfl := Nat.succ.inj hr; exact lt)
      have := card_le_univ S
      omega
    exact lower.trans (relax E _ he)

open ShiftPIR ShiftPIR.Sparse

variable {X : Type} [Fintype X] [DecidableEq X]
variable (H : I → Finset X) (rank : I × X → ℕ)

def offset (i : I) (p : X) : ℤ := ((Fintype.card I : ℤ) + 3)^rank (i,p)

omit [DecidableEq I] [Fintype X] [DecidableEq X] in
theorem offset_eq (i : I) (p : X) :
    (offset rank i p : ℚ) = rankedOffsets rank i p := by
  simp [offset,rankedOffsets]

def constraints (S : Finset I) (V : I → Finset X) : Edges I :=
  ((univ : Finset (I × I × X)).filter fun t =>
    t.2.2 ∈ V t.1 ∧ t.2.1 ∈ S ∧ t.2.2 ∈ H t.2.1 ∧ t.2.1 ≠ t.1).image
    fun t => (t.1,t.2.1,offset rank t.1 t.2.2 - offset rank t.2.1 t.2.2)

def check (S : Finset I) (V : I → Finset X) : Bool :=
  decide (∀ i, ∀ p ∈ V i, p ∈ H i ∧ i ∈ S) && accepts (constraints H rank S V)

theorem check_eq (S : Finset I) (V : I → Finset X) :
    check H rank S V = true ↔ Prescribed H (rankedOffsets rank) S V := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq,correct]
  constructor
  · rintro ⟨g,x,hx⟩
    refine ⟨x,fun i p hp => ⟨(g i p hp).1,(g i p hp).2,?_⟩⟩
    intro j hj pj ne
    have hm : (i,j,offset rank i p - offset rank j p) ∈ constraints H rank S V :=
      mem_image.mpr ⟨(i,j,p),mem_filter.mpr ⟨mem_univ _,hp,hj,pj,ne⟩,rfl⟩
    simpa only [Int.cast_sub,offset_eq] using hx _ hm
  · rintro ⟨x,g⟩
    refine ⟨fun i p hp => ⟨(g i p hp).1,(g i p hp).2.1⟩,x,?_⟩
    intro e he
    obtain ⟨⟨i,j,p⟩,hh,rfl⟩ := mem_image.mp he
    obtain ⟨hp,hj,pj,ne⟩ := (mem_filter.mp hh).2
    simpa only [Int.cast_sub,offset_eq] using (g i p hp).2.2 j hj pj ne

def weight (S : Finset I) (U : I → Finset X) : Bit :=
  ∑ V : Assignment H, if (∀ i, U i ⊆ V.1 i) ∧ check H rank S V.1 = true then 1 else 0

theorem weight_eq (S : Finset I) (U : I → Finset X) :
    weight H rank S U = direct H (rankedOffsets rank) S U := by
  apply sum_congr rfl
  intro V _
  have eq : (∀ i, U i ⊆ V.1 i) ↔ U ≤ V.1 := Iff.rfl
  by_cases h : U ≤ V.1
  · have huv := eq.mpr h
    by_cases hc : check H rank S V.1 = true
    · have hw := (check_eq H rank S V.1).mp hc
      rw [if_pos ⟨huv,hc⟩]
      simp [ind,h,hw]
    · have hw := mt (check_eq H rank S V.1).mpr hc
      rw [if_neg (fun he => hc he.2)]
      simp [ind,h,hw]
  · rw [if_neg (fun he => h (eq.mp he.1))]
    simp [ind,h]

theorem witness (inj : Function.Injective rank) :
    ∃ W : Witness H, W.μ = weight H rank := by
  obtain ⟨W,hw⟩ := direct_witness H (rankedOffsets rank) (ranked_bound rank inj)
  refine ⟨W,?_⟩
  rw [hw]
  funext S U
  exact (weight_eq H rank S U).symm

end BF
end Cells
