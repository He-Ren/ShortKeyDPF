import Budget
import EdgeResult

/-! Lengths of concatenated fixed-width DPF packets, in order of increasing
prefix width. The layer at index j has j+1 address bits. -/

namespace FSSLength

open Finset

def pack (n : ℕ) (w : ℕ → List Bool) : List Bool :=
  (List.range n).flatMap fun j => w (j + 1)

theorem pack_length (n : ℕ) (w : ℕ → List Bool) :
    (pack n w).length = ∑ j ∈ range n, (w (j+1)).length := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    simp [pack, List.range_succ]

def tri (n : ℕ) := ∑ j ∈ range n, (j+1)

theorem triangle (n : ℕ) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    unfold tri at *
    rw [sum_range_succ, mul_add, ih]
    ring

/-- Bound blocks of k consecutive levels without choosing a real root. -/
theorem blocks (k r C : ℕ) (B : ℕ → ℕ) (hk : 0 < k)
    (hb : ∀ i, 0 < i → B i ^ k ≤ C * 2 ^ i) :
    ∑ j ∈ range (r*k), B (j+1) ≤ 2*C*k*(2^r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have each : ∀ j ∈ range k, B (r*k+j+1) ≤ C*2^(r+1) := by
      intro j hj
      have hj' := mem_range.mp hj
      apply (Nat.pow_le_pow_iff_left hk.ne').mp
      refine (hb _ (by omega)).trans ?_
      rw [mul_pow, ← pow_mul]
      have hc : C ≤ C ^ k := Nat.le_self_pow hk.ne' C
      exact Nat.mul_le_mul hc (Nat.pow_le_pow_right (by decide) (by rw [Nat.succ_mul]; omega))
    rw [Nat.succ_mul, sum_range_add]
    refine (Nat.add_le_add ih (sum_le_sum each)).trans ?_
    simp only [sum_const, card_range, smul_eq_mul]
    have e : 2^(r+1) - 1 = (2^r - 1) + 2^r := by
      have : 0 < (2:ℕ)^r := by positivity
      rw [pow_succ]
      omega
    rw [e, pow_succ]
    exact le_of_eq (by ring)

theorem geometric (k n r C : ℕ) (B : ℕ → ℕ) (hk : 0 < k)
    (hr : n ≤ r*k) (hb : ∀ i, 0 < i → B i ^ k ≤ C * 2 ^ i) :
    ∑ j ∈ range n, B (j+1) ≤ 2*C*k*(2^r - 1) :=
  (sum_le_sum_of_subset (range_mono hr)).trans (blocks k r C B hk hb)

def edge (d κ ℓ : ℕ) (q B : ℕ → ℕ) (i : ℕ) :=
  2*(d+1)*(κ + q i*(κ+2) + ℓ*B i)

theorem edge_bound (d κ ℓ n C Y : ℕ) (q B : ℕ → ℕ)
    (hq : ∀ i, 0 < i → q i ≤ C*i) (hy : ∑ j ∈ range n, B (j+1) ≤ Y) :
    ∑ j ∈ range n, edge d κ ℓ q B (j+1) ≤
      2*(d+1)*(n*κ + C*tri n*(κ+2) + ℓ*Y) := by
  have hq' : ∑ j ∈ range n, q (j+1) ≤ C*tri n := by
    unfold tri
    rw [mul_sum]
    exact sum_le_sum fun j _ => hq _ (by omega)
  simp only [edge, ← mul_sum, sum_add_distrib, sum_const, card_range,
    smul_eq_mul, ← sum_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hq') _) (Nat.mul_le_mul_left _ hy))

theorem cap (k n κ C : ℕ) (B : ℕ → ℕ) (hk : 0 < k) (hcap : 2^n ≤ κ^k)
    (hb : ∀ i, 0 < i → B i ^ k ≤ C * 2 ^ i) :
    ∑ j ∈ range n, B (j+1) ≤ n*(C*κ) := by
  have each : ∀ j ∈ range n, B (j+1) ≤ C*κ := by
    intro j hj
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    refine (hb _ (by omega)).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.le_self_pow hk.ne' C)
      ((Nat.pow_le_pow_right (by decide) (mem_range.mp hj)).trans hcap)
  simpa using sum_le_sum each

/-- d+2 parties and u additional bits for a separate vector correction. -/
def root (d κ u i : ℕ) := κ + 2 * Budget.fieldBits d κ i + u

theorem root_bound (d κ u n : ℕ) (hk : 1 ≤ κ) :
    ∑ j ∈ range n, root d κ u (j+1) ≤
      5*(tri n + n*(1+(d+2)*κ)) + n*u := by
  have H : ∀ j ∈ range n, root d κ u (j+1) ≤ 5*((j+1) + (1+(d+2)*κ)) + u := by
    intro j _
    rw [← add_assoc (j+1)]
    exact Budget.vector_budget d κ _ _ hk
  refine (sum_le_sum H).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib]
  simp [tri]

/-- Choose actual verified bit-output schemes at all positive prefix widths.
The extra multiplier ℓ in the vector cost is an arithmetic parameter. -/
theorem available (d k : ℕ) (hk : 0 < k) :
    ∃ (C : ℕ) (q B : ℕ → ℕ), 0 < C ∧
      (∀ i, 0 < i → EdgeResult.Verified d i (q i) (B i)) ∧
      ∀ n κ ℓ : ℕ, (∀ r, n ≤ r*k →
        ∑ j ∈ range n, edge d κ ℓ q B (j+1) ≤
          2*(d+1)*(n*κ + C*tri n*(κ+2) + ℓ*(2*C*k*(2^r - 1)))) ∧
        (2^n ≤ κ^k →
        ∑ j ∈ range n, edge d κ ℓ q B (j+1) ≤
          2*(d+1)*(n*κ + C*tri n*(κ+2) + ℓ*(n*(C*κ)))) := by
  obtain ⟨C,hC,H⟩ := EdgeResult.full d k hk
  have aux : ∀ i : ℕ, ∃ q B, 0 < i →
      q ≤ C*i ∧ B^k ≤ C*2^i ∧ EdgeResult.Verified d i q B := by
    intro i
    by_cases pos : 0 < i
    · obtain ⟨q,B,_,hq,hb,scheme,_⟩ := H i pos
      exact ⟨q,B,fun _ => ⟨hq,hb,scheme⟩⟩
    · exact ⟨0,0,fun hi => (pos hi).elim⟩
  choose q B spec using aux
  have hq := fun i h => (spec i h).1
  have hb := fun i h => (spec i h).2.1
  refine ⟨C,q,B,hC,fun i h => (spec i h).2.2,?_⟩
  intro n κ ℓ
  exact ⟨fun r hr => edge_bound d κ ℓ n C _ q B hq (geometric k n r C B hk hr hb),
    fun hc => edge_bound d κ ℓ n C _ q B hq (cap k n κ C B hk hc hb)⟩

end FSSLength

#print axioms FSSLength.pack_length
#print axioms FSSLength.triangle
#print axioms FSSLength.geometric
#print axioms FSSLength.edge_bound
#print axioms FSSLength.cap
#print axioms FSSLength.root_bound
#print axioms FSSLength.available
