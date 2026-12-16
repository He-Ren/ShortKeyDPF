import PRG
import Hybrid

/-! Summing the signed single-key reductions and charging collision repair. -/
namespace CoinsProof
open NestedHybrid

private theorem sum_tests (q : ℕ) (f : ℕ → ℤ) (D c : ℚ)
    (h : ∀ j, j < q → |(f j : ℚ) / D| ≤ c) :
    |(series q f : ℚ) / D| ≤ (q : ℚ) * c := by
  induction q generalizing f with
  | zero => simp [series]
  | succ q ih =>
    have h0 := h 0 (by omega)
    have ht := ih (fun j => f (j+1)) (fun j hj => h (j+1) (by omega))
    rw [series, Int.cast_add, add_div, Nat.cast_succ, add_mul, one_mul, add_comm _ c]
    exact (abs_add_le _ _).trans (add_le_add h0 ht)

theorem combine_tests (q : ℕ) (z : ℤ) (f g : ℕ → ℤ) (D ε : ℚ) (n κ : ℕ)
    (hc : |(z : ℚ) / D| ≤ 2 * n * ε)
    (hf : ∀ j, j < q → |(f j : ℚ) / D| ≤ 2 * κ * ε)
    (hg : ∀ j, j < q → |(g j : ℚ) / D| ≤ 2 * κ * ε) :
    |((z + series q f - series q g : ℤ) : ℚ) / D| ≤
      (2 * n + 4 * (q : ℚ) * κ) * ε := by
  rw [Int.cast_sub, Int.cast_add, sub_div, add_div]
  have left := sum_tests q f D _ hf
  have right := sum_tests q g D _ hg
  apply le_trans (abs_sub _ _)
  apply le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add hc left)) right)
  exact le_of_eq (by ring)

private theorem abs_quot (a b : ℚ) (hb : 0 < b) : |a / b| ≤ |a| / b := by
  rw [abs_le, ← neg_div]
  exact ⟨div_le_div_of_nonneg_right (neg_abs_le a) hb.le,
    div_le_div_of_nonneg_right (le_abs_self a) hb.le⟩

theorem add_repair {a b : ℤ} {x y κ : ℕ} {u : ℚ} (hx : 0 < x) (hy : 0 < y)
    (h : (a - b).natAbs * 2 ^ κ ≤ x * (2 * y))
    (hb : |(b : ℚ) / (x * (y : ℚ))| ≤ u) :
    |(a : ℚ) / (x * (y : ℚ))| ≤ u + 2 / (2 : ℚ)^κ := by
  have denom : 0 < (x : ℚ) * y :=
    mul_pos (by exact_mod_cast hx) (by exact_mod_cast hy)
  have scale : 0 < (2 : ℚ) ^ κ := pow_pos (by decide) _
  have delta : |((a - b : ℤ) : ℚ) / (x * (y : ℚ))| ≤ 2 / (2 : ℚ)^κ := by
    apply le_trans (abs_quot _ _ denom)
    rw [div_le_div_iff₀ denom scale, ← Int.cast_abs, ← Int.cast_natAbs,
      mul_left_comm (2 : ℚ) (x : ℚ)]
    exact_mod_cast h
  have both := (abs_add_le _ _).trans (add_le_add hb delta)
  rw [← add_div, ← Int.cast_add, add_sub_cancel] at both
  exact both

end CoinsProof
