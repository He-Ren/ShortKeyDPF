import ShiftWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Parity cubature for finite families of strict affine comparisons over the rationals.
It suffices that a predicate be constant on each sign cell. We never need a
topological Euler characteristic, nor an integration or projection theorem. -/
noncomputable section
namespace Cells
open ShiftPIR
open scoped Classical
variable {I A : Type}

def mix (x y : I → ℚ) (t : ℚ) : I → ℚ := fun i => x i + t * (y i - x i)

def Good (P : (I → ℚ) → Prop) : Prop :=
  ∀ x y, P x → P y → ∃ d : ℚ, 1 < d ∧ ∀ t : ℚ, 0 ≤ t → t ≤ d → P (mix x y t)

theorem goodTrue : Good (I:=I) (fun _ => True) :=
  fun _ _ _ _ => ⟨2, by norm_num, fun _ _ _ => trivial⟩

theorem goodAnd {P Q : (I → ℚ) → Prop} (a : Good P) (b : Good Q) :
    Good (fun x => P x ∧ Q x) := by
  intro x y hx hy
  obtain ⟨d,hd,dd⟩ := a x y hx.1 hy.1
  obtain ⟨e,he,ee⟩ := b x y hx.2 hy.2
  exact ⟨min d e,lt_min hd he,fun t u v =>
    ⟨dd t u (le_trans v (min_le_left _ _)),ee t u (le_trans v (min_le_right _ _))⟩⟩

theorem goodAll {J : Type} [Fintype J] (P : J → (I → ℚ) → Prop)
    (h : ∀ j, Good (P j)) : Good (fun x => ∀ j, P j x) := by
  suffices a : ∀ s : Finset J, Good (fun x => ∀ j ∈ s, P j x) by
    simpa using a Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (goodTrue (I:=I))
  | @insert i s _ ih => simpa only [Finset.forall_mem_insert] using goodAnd (h i) ih

structure Plane (I : Type) where
  val : (I → ℚ) → ℚ
  affine : ∀ x y t, val (mix x y t) = val x + t * (val y - val x)

def neg (f : Plane I) : Plane I where
  val x := -f.val x
  affine x y t := by rw [f.affine]; ring

theorem lower (f : Plane I) : Good (fun x => f.val x < 0) := by
  intro x y hx hy
  by_cases h : f.val y ≤ f.val x
  · refine ⟨2, by norm_num, fun t ht _ => ?_⟩
    dsimp only
    rw [f.affine]
    exact lt_of_le_of_lt (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht
      (sub_nonpos.mpr h))) hx
  · have hd : 0 < f.val y - f.val x := sub_pos.mpr (lt_of_not_ge h)
    let d := (-f.val x)/(f.val y - f.val x)
    have dd : 1 < d := by unfold d; rw [lt_div_iff₀ hd]; linarith
    refine ⟨(1+d)/2, by linarith, fun t _ ht => ?_⟩
    dsimp only
    rw [f.affine]
    have e := (lt_div_iff₀ hd).mp (show t < d by linarith)
    linarith

theorem upper (f : Plane I) : Good (fun x => 0 < f.val x) := by
  simpa [neg] using lower (neg f)

theorem middle (f : Plane I) : Good (fun x => f.val x = 0) := by
  intro x y hx hy
  exact ⟨2, by norm_num, fun t _ _ => by dsimp only; rw [f.affine,hx,hy]; ring⟩

def ind (p : Prop) : Bit := if p then 1 else 0
def mass (l : List A) (P : A → Prop) := (l.map (fun x => ind (P x))).sum

theorem split_exists {D : (I → ℚ) → Prop} (g : Good D) (f : Plane I) :
    ind (∃ x, D x ∧ f.val x < 0) + ind (∃ x, D x ∧ f.val x = 0) +
        ind (∃ x, D x ∧ 0 < f.val x) = ind (∃ x, D x) := by
  let L := ∃ x, D x ∧ f.val x < 0
  let M := ∃ x, D x ∧ f.val x = 0
  let R := ∃ x, D x ∧ 0 < f.val x
  have lr : L → R → M := by
    rintro ⟨x,hx,fx⟩ ⟨y,hy,fy⟩
    obtain ⟨d,hd,ok⟩ := g x y hx hy
    have hp : 0 < f.val y - f.val x := by linarith
    let t := -f.val x / (f.val y - f.val x)
    have t0 : 0 ≤ t := div_nonneg (by linarith) hp.le
    have t1 : t < 1 := by unfold t; rw [div_lt_iff₀ hp]; linarith
    refine ⟨_,ok t t0 (by linarith),?_⟩
    rw [f.affine]
    unfold t
    rw [div_mul_cancel₀ _ hp.ne',add_neg_cancel]
  have lm : L → M → R := by
    rintro ⟨x,hx,fx⟩ ⟨y,hy,fy⟩
    obtain ⟨d,hd,ok⟩ := g x y hx hy
    refine ⟨_,ok d (by linarith) le_rfl, ?_⟩
    rw [f.affine, fy]
    nlinarith
  have rm : R → M → L := by
    rintro ⟨x,hx,fx⟩ ⟨y,hy,fy⟩
    obtain ⟨d,hd,ok⟩ := g x y hx hy
    refine ⟨_,ok d (by linarith) le_rfl, ?_⟩
    rw [f.affine, fy]
    nlinarith
  have ex : (∃ x,D x) ↔ L ∨ M ∨ R := by
    constructor
    · rintro ⟨x,hx⟩
      rcases lt_trichotomy (f.val x) 0 with h|h|h
      · exact .inl ⟨x,hx,h⟩
      · exact .inr (.inl ⟨x,hx,h⟩)
      · exact .inr (.inr ⟨x,hx,h⟩)
    · rintro (⟨x,hx,_⟩|⟨x,hx,_⟩|⟨x,hx,_⟩) <;> exact ⟨x,hx⟩
  change ind L + ind M + ind R = _
  rw [propext ex]
  by_cases l : L <;> by_cases m : M <;> by_cases r : R <;>
    first | exact (l (rm r m)).elim | exact (m (lr l r)).elim |
      exact (r (lm l m)).elim | simp [ind,l,m,r,twice]

theorem sum_regions (fs : List (Plane I)) (D : (I → ℚ) → Prop) (g : Good D) :
    ∃ l : List (I → ℚ), ∀ P : (I → ℚ) → Prop, Good P →
      (∀ x y, D x → D y → (∀ f ∈ fs, f.val x < 0 ↔ f.val y < 0) → P x → P y) →
      mass l P = ind (∃ x, D x ∧ P x) := by
  induction fs generalizing D with
  | nil =>
    by_cases ex : ∃ x,D x
    · obtain ⟨x,hx⟩ := ex
      refine ⟨[x],fun P _ h => ?_⟩
      have e : (∃ z, D z ∧ P z) ↔ P x := by
        constructor
        · rintro ⟨z,hz,hp⟩
          exact h z x hz hx (by simp) hp
        · exact fun hp => ⟨x,hx,hp⟩
      simp [mass,e]
    · refine ⟨[],fun P _ _ => ?_⟩
      simp [mass,ind,show ¬ ∃ z, D z ∧ P z from fun ⟨z,hz,_⟩ => ex ⟨z,hz⟩]
  | cons f fs ih =>
    obtain ⟨l,hl⟩ := ih _ (goodAnd g (lower f))
    obtain ⟨m,hm⟩ := ih _ (goodAnd g (middle f))
    obtain ⟨r,hr⟩ := ih _ (goodAnd g (upper f))
    refine ⟨l++m++r,fun P gp h => ?_⟩
    have hl' := hl P gp fun x y dx dy e => h x y dx.1 dy.1 (by
      simp only [List.forall_mem_cons]; exact ⟨iff_of_true dx.2 dy.2,e⟩)
    have hm' := hm P gp fun x y dx dy e => h x y dx.1 dy.1 (by
      simp only [List.forall_mem_cons]; exact ⟨by simp [dx.2,dy.2],e⟩)
    have hr' := hr P gp fun x y dx dy e => h x y dx.1 dy.1 (by
      simp only [List.forall_mem_cons]; exact ⟨iff_of_false (not_lt.mpr dx.2.le) (not_lt.mpr dy.2.le),e⟩)
    have cat (a b : List (I → ℚ)) : mass (a++b) P = mass a P + mass b P := by
      simp [mass]
    rw [cat,cat,hl',hm',hr']
    simpa only [and_assoc, and_left_comm, and_comm] using split_exists (goodAnd g gp) f

theorem sample (fs : List (Plane I)) :
    ∃ l : List (I → ℚ), ∀ P : (I → ℚ) → Prop, Good P →
      (∀ x y, (∀ f ∈ fs, f.val x < 0 ↔ f.val y < 0) → P x → P y) →
      mass l P = ind (∃ x, P x) := by
  obtain ⟨l,hl⟩ := sum_regions fs _ goodTrue
  exact ⟨l,fun P gp h => by simpa using hl P gp (fun x y _ _ => h x y)⟩
end Cells
