import Fingerprint
import Mathlib.FieldTheory.Finite.GaloisField

/-!
Bit counts for the common correction words and their field fingerprints.

Here d is the number of inner layers, so the number of parties is d + 2.
The count assumes a fixed public role for each party. A compressed key
consists of a κ-bit seed and two field elements. The word-count parameter
bounds the bits used to index generator inputs, without any distributional
assumption on the correction words.
-/

namespace Budget

def pubLen (d κ n : ℕ) : ℕ :=
  n * (κ + 2) + 1 + d * (κ * (κ + 2) + 1)

def entropy (d κ n : ℕ) : ℕ := n + 1 + 2 * (d + 1) * κ

def fieldBits (d κ n : ℕ) : ℕ :=
  CW.exponent (entropy d κ n) κ (pubLen d κ n)

def roundPow2 (t : ℕ) : ℕ := 2 ^ Nat.clog 2 t

def roundedBits (d κ n : ℕ) : ℕ := roundPow2 (fieldBits d κ n)

theorem fieldBits_pos (d κ n : ℕ) : 0 < fieldBits d κ n := by
  unfold fieldBits CW.exponent entropy
  omega

/-- The ceiling matters for small integers, especially 3 and 5. -/
theorem twice_clog : ∀ u : ℕ, 2 * Nat.clog 2 u ≤ u + 1
  | 0 => by simp
  | 1 => by simp
  | 2 => by
    have h : Nat.clog 2 2 ≤ 1 := (Nat.le_pow_iff_clog_le (by decide)).mp (by decide)
    omega
  | 3 => by
    have h : Nat.clog 2 3 ≤ 2 := (Nat.le_pow_iff_clog_le (by decide)).mp (by decide)
    omega
  | u + 4 => by
    have prev := twice_clog (u + 2)
    have step : Nat.clog 2 (u + 4) ≤ Nat.clog 2 (u + 2) + 1 := by
      apply (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
      rw [pow_succ]
      have := Nat.le_pow_clog (by decide : 1 < 2) (u + 2)
      omega
    omega

private theorem seed_factor (κ : ℕ) (hk : 1 ≤ κ) : κ + 3 ≤ 2 ^ (κ + 1) := by
  have h : κ < 2 ^ κ := Nat.lt_two_pow_self
  rw [pow_succ]
  omega

/-- The algebraic upper bound uses T+1 ≤ (n+1+dκ)(κ+3). -/
theorem log_pub_bound (d κ n : ℕ) (hk : 1 ≤ κ) :
    2 * Nat.clog 2 (pubLen d κ n + 1) ≤ n + d * κ + 2 * κ + 4 := by
  let u := n + 1 + d * κ
  have hprod : pubLen d κ n + 1 ≤ u * (κ + 3) := by
    unfold pubLen u
    nlinarith [Nat.mul_le_mul_left d hk]
  have hlog : Nat.clog 2 (pubLen d κ n + 1) ≤ Nat.clog 2 u + (κ + 1) := by
    apply (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
    rw [pow_add]
    exact hprod.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) u) (seed_factor κ hk))
  have h := twice_clog u
  unfold u at h hlog
  omega

/-- The private seed, the evaluation point and the polynomial value. -/
theorem key_bound (d κ n : ℕ) (hk : 1 ≤ κ) :
    κ + 2 * fieldBits d κ n ≤ 5 * (n + 1 + (d + 2) * κ) := by
  unfold fieldBits CW.exponent entropy
  nlinarith [log_pub_bound d κ n hk]

/-- Exact bit count for m = d + 2 parties, before the coarse factor-five estimate. -/
theorem key_exact (d κ n : ℕ) :
    κ + 2 * fieldBits d κ n =
      2*n + (4*(d+2)-1)*κ + 2*Nat.clog 2 (pubLen d κ n + 1) + 2 := by
  unfold fieldBits CW.exponent entropy
  rw [show 4*(d+2)-1 = 4*d+7 by omega]
  ring

/-- Retain the same field and append the outer vector correction separately. -/
theorem vector_budget (d κ n b : ℕ) (hk : 1 ≤ κ) :
    κ + 2 * fieldBits d κ n + b ≤ 5 * (n + 1 + (d+2)*κ) + b :=
  Nat.add_le_add_right (key_bound d κ n hk) b

/-- This integer constant is attained when zero-bit addresses are allowed. -/
theorem key_bound_example :
    1 + 2 * fieldBits 4 1 0 = 5 * (0 + 1 + (4 + 2) * 1) := by
  have low : 4 < Nat.clog 2 18 := (Nat.pow_lt_iff_lt_clog (by decide)).mp (by decide)
  have high : Nat.clog 2 18 ≤ 5 := (Nat.le_pow_iff_clog_le (by decide)).mp (by decide)
  change 1 + 2 * (12 + Nat.clog 2 18) = 35
  omega

/-- Rounding the extension degree rather than the field cardinality. -/
theorem round_bounds (t : ℕ) (ht : 0 < t) :
    t ≤ roundPow2 t ∧ roundPow2 t < 2 * t := by
  constructor
  · exact Nat.le_pow_clog (by decide) t
  · by_cases one : t = 1
    · subst t
      simp [roundPow2, Nat.clog_one_right]
    · have h : 1 < t := by omega
      have low := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
      have e := Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) h)
      unfold roundPow2
      calc
        _ = 2 ^ (Nat.clog 2 t).pred.succ := congrArg (fun j : ℕ => 2 ^ j) e.symm
        _ < 2 * t := by rw [Nat.pow_succ]; omega

theorem rounded_ge (d κ n : ℕ) : fieldBits d κ n ≤ roundedBits d κ n :=
  (round_bounds _ (fieldBits_pos d κ n)).1

theorem rounded_bound (d κ n : ℕ) (hk : 1 ≤ κ) :
    κ + 2 * roundedBits d κ n < 10 * (n + 1 + (d + 2) * κ) := by
  have h := (round_bounds _ (fieldBits_pos d κ n)).2
  have k := key_bound d κ n hk
  unfold roundedBits
  omega

/-- Any positive extension degree is possible over the two-element field. -/
theorem field_exists (t : ℕ) (ht : 0 < t) :
    ∃ (K : Type) (_ : Field K) (f : Fintype K), @Fintype.card K f = 2 ^ t := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 t) := Fintype.ofFinite _
  refine ⟨GaloisField 2 t, inferInstance, inferInstance, ?_⟩
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 t ht.ne'

/-- The bit count is realizable by a bijection. This counting argument
    does not assert an efficient algorithm for computing that bijection. -/
theorem key_equiv (κ t : ℕ) (K : Type) [Fintype K] (hK : Fintype.card K = 2 ^ t) :
    Nonempty ((Fin (2 ^ κ) × K × K) ≃ CW.Word (κ + 2 * t)) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp [CW.Word, Fintype.card_fun, hK, two_mul, pow_add]

end Budget
