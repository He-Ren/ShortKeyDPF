import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
An entirely integer estimate for the number of multilinear monomials
of bounded degree.  The choice of constants is deliberately conservative.
-/
namespace LiftPIR
open Finset

def volume (n b : ℕ) : ℕ := ∑ j ∈ range (b+1), n.choose j

theorem weighted (n b : ℕ) {r : ℕ} (hr : 0 < r) :
    volume n b * r^n ≤ r^b * (r+1)^n := by
  have trunc : volume n b = ∑ j ∈ range (min b n + 1), n.choose j := by
    symm
    apply sum_subset (range_mono (Nat.succ_le_succ (min_le_left _ _)))
    intro i hi h
    rw [mem_range] at hi
    simp only [mem_range] at h
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [trunc, Nat.add_comm r 1, add_pow, sum_mul, mul_sum]
  simp only [Nat.cast_id, one_pow, one_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ (min_le_right b n))) (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  have hi' : i ≤ b := by omega
  have hi'' : i ≤ n := by omega
  have h : r^n ≤ r^b * r^(n-i) := by
    calc
      _ = r^i * r^(n-i) := by rw [Nat.mul_comm, Nat.pow_sub_mul_pow r hi'']
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr hi')
  exact (Nat.mul_le_mul_left _ h).trans_eq (by ring)

/-- Bernoulli's inequality, with no division. -/
theorem one_step (r k : ℕ) :
    r * (r+1)^k ≤ r^(k+1) + k*(r+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = r * (r+1)^k * r + r*(r+1)^k := by ring
      _ ≤ (r^(k+1) + k*(r+1)^k)*r + (r+1)*(r+1)^k :=
        Nat.add_le_add (Nat.mul_le_mul_right r ih)
          (Nat.mul_le_mul_right _ (Nat.le_succ r))
      _ = r^(k+1+1) + k*((r+1)^k*r) + (r+1)^(k+1) := by ring
      _ ≤ r^(k+1+1) + k*((r+1)^k*(r+1)) + (r+1)^(k+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_left k (Nat.mul_le_mul_left _ (Nat.le_succ r))) _) _
      _ = _ := by ring

theorem growth {k : ℕ} (hk : 0 < k) :
    3*(4*k+1)^k ≤ 4*(4*k)^k := by
  have h := one_step (4*k) k
  rw [Nat.pow_succ (4*k), Nat.mul_comm _ (4*k), Nat.mul_assoc, Nat.mul_assoc] at h
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [mul_left_comm k 3, mul_left_comm k 4]
  omega

theorem absorb (n u : ℕ) (h : 2*u ≤ n) :
    2^u * 4^n ≤ 2^n * 3^n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  calc
    _ = (2*4^2)^u * 4^a := by rw [Nat.pow_add, Nat.pow_mul, Nat.mul_pow, Nat.mul_assoc]
    _ ≤ ((2*3)^2)^u * (2*3)^a := Nat.mul_le_mul
        (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_pow]

theorem swap_pow (a b c : ℕ) : (a^b)^c = (a^c)^b := by
  rw [← Nat.pow_mul, Nat.mul_comm b c, Nat.pow_mul]

theorem volume_pow {n b k r : ℕ} (hr : 0 < r)
    (hg : 3*(r+1)^k ≤ 4*r^k) (h : 2*(r*(b*k)) ≤ n) :
    (volume n b)^k ≤ 2^n := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < 3 from by decide) (n := n))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hr (n := n*k))
  calc
    _ = (volume n b * r^n)^k * 3^n := by rw [Nat.mul_pow, Nat.pow_mul]; ring
    _ ≤ (r^b * (r+1)^n)^k * 3^n :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (weighted n b hr) _)
    _ = r^(b*k) * (3*(r+1)^k)^n := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_mul, swap_pow (r+1) n k]
      ring
    _ ≤ r^(b*k) * (4*r^k)^n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg _)
    _ = r^(b*k) * 4^n * r^(n*k) := by
      rw [Nat.mul_pow, swap_pow r k n, Nat.pow_mul r n k, Nat.mul_assoc]
    _ ≤ 2^(r*(b*k)) * 4^n * r^(n*k) := by
      rw [Nat.pow_mul 2]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _))
    _ ≤ _ := Nat.mul_le_mul_right _ (absorb _ _ h)

/-- A sufficient group parameter for B^k ≤ 2^n. -/
def threshold (k : ℕ) := 12 * (4*k) * k

theorem threshold_large {k : ℕ} (hk : 0 < k) : 6 < threshold k := by
  have h : 1 ≤ k := hk
  exact Nat.lt_of_lt_of_le (show 6 < 12*(4*1)*1 from by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left 4 h)) h)

theorem answer_budget {n t k : ℕ} (hk : 0 < k) (hn : threshold k ≤ n)
    (ht : 0 < t) (h : threshold k * (t-1) ≤ n) :
    (volume n (3*t))^k ≤ 2^n := by
  apply volume_pow (Nat.mul_pos (by decide) hk) (growth hk)
  have ha : threshold k * t ≤ n+n := by
    rw [← Nat.sub_add_cancel ht, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add h hn
  have he : threshold k * t = 2 * (2*(4*k*(3*t*k))) := by
    unfold threshold
    ring
  omega

end LiftPIR
