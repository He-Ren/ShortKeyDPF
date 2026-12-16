import PRG
import Coins

/-! Exact averaging over an arbitrary list of coins. Repeated entries have
their full multiplicity. All identities hold for the empty list as well. -/
noncomputable section
namespace CoinsProof
open TreePRG NestedHybrid

variable {X : Type} {κ : ℕ}

theorem mean_sub (xs : List X) (f g : X → ℚ) :
    meanList xs (fun x => f x - g x) = meanList xs f - meanList xs g := by
  have eq : (xs.map fun x => f x - g x).sum = (xs.map f).sum - (xs.map g).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  unfold meanList
  rw [eq, sub_div]

theorem mean_mul (xs : List X) (c : ℚ) (f : X → ℚ) :
    meanList xs (fun x => c * f x) = c * meanList xs f := by
  have eq : (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  unfold meanList
  rw [eq, mul_div_assoc]

theorem mean_count (xs : List X) (f : X → ℤ) :
    meanList xs (fun x => (f x : ℚ)) = (NestedHybrid.total xs f : ℚ) / xs.length := by
  have eq : (xs.map fun x => (f x : ℚ)).sum = (NestedHybrid.total xs f : ℚ) := by
    induction xs with
    | nil => simp [NestedHybrid.total]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, NestedHybrid.total, Int.cast_add, ih]
  unfold meanList
  rw [eq]

theorem mean_range (xs : List X) (f : X → ℚ) (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ meanList xs f ∧ meanList xs f ≤ 1 := by
  have bounds : 0 ≤ (xs.map f).sum ∧ (xs.map f).sum ≤ (xs.length : ℚ) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      exact ⟨add_nonneg (h x).1 ih.1,
        (add_le_add (h x).2 ih.2).trans_eq (add_comm _ _)⟩
  unfold meanList
  refine ⟨div_nonneg bounds.1 (Nat.cast_nonneg _), ?_⟩
  by_cases em : xs = []
  · simp [em]
  · have hp : 0 < (xs.length : ℚ) := by
      exact_mod_cast (List.length_pos_of_ne_nil em)
    rw [div_le_iff₀ hp, one_mul]
    exact bounds.2

private theorem mean_avg {A : Type} [Fintype A] (xs : List X) (f : X → A → ℚ) :
    meanList xs (fun x => avg (f x)) =
      avg (fun a => meanList xs (fun x => f x a)) := by
  have eq : (xs.map fun x => avg (f x)).sum =
      avg (fun a => (xs.map fun x => f x a).sum) := by
    induction xs with
    | nil => simp [avg]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      unfold avg
      rw [Finset.sum_add_distrib, add_div]
  unfold meanList
  rw [eq]
  unfold avg
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  ring

theorem mean_gap (G : NestedDPF.Tree.Expand κ) (xs : List X) (f : X → Block κ → ℚ) :
    meanList xs (fun x => TreePRG.gap G (f x)) =
      TreePRG.gap G (fun e => meanList xs (fun x => f x e)) := by
  unfold TreePRG.gap
  rw [mean_sub, mean_avg xs (fun x s => f x (G s)), mean_avg xs f]

end CoinsProof
