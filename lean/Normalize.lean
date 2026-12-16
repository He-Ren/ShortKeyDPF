import CompressedGame

namespace CompressedGame

/-- Convert the acceptance-count bound to an exact rational advantage bound.
    The raw and repaired experiments both have xs * q equally weighted runs. -/
theorem normalize_counts {gap κ d B xs q : ℕ} (hx : 0 < xs) (hq : 0 < q)
    (h : gap * 2 ^ κ ≤ ((2*d+1) * B) * 2 ^ κ + xs * (2 * q)) :
    (gap : ℚ) / (xs * (q : ℚ)) ≤
      (2 * (d : ℚ) + 1) * ((B : ℚ) / (xs * (q : ℚ))) + 2 / (2 : ℚ) ^ κ := by
  have denom : 0 < (xs : ℚ) * q :=
    mul_pos (by exact_mod_cast hx) (by exact_mod_cast hq)
  have scale : 0 < (2 : ℚ) ^ κ := pow_pos (by decide) _
  rw [← mul_div_assoc, div_le_iff₀ denom, add_mul, div_mul_cancel₀ _ denom.ne',
    div_mul_eq_mul_div]
  apply (mul_le_mul_iff_of_pos_right scale).mp
  rw [add_mul, div_mul_cancel₀ _ scale.ne', mul_left_comm (2 : ℚ) (xs : ℚ)]
  exact_mod_cast h

end CompressedGame
