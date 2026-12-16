import Short

/-!
On domains of size at most κ^k, the answer term in the edge compiler
is at most Cκ. The same protocol works for all admissible κ.
-/
namespace Paper

theorem edge_poly (d k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∃ q B : ℕ, n ≤ q ∧ q ≤ C*n ∧
      B^k ≤ C*2^n ∧ LiftEdge.Verified d n q B ∧
      ∀ κ : ℕ, 1 ≤ κ → 2^n ≤ κ^k →
        2*(d+1)*(κ + q*(κ+2) + B) ≤ 2*(d+1)*(1+4*C)*κ*n := by
  obtain ⟨C,hC,H⟩ := edge d k hk
  refine ⟨C,hC,?_⟩
  intro n hn
  obtain ⟨q,B,hnq,hq,hB,hP⟩ := H n hn
  refine ⟨q,B,hnq,hq,hB,hP,?_⟩
  intro κ hκ hN
  have hb : B ≤ C*κ :=
    LiftPIR.root_bound hC hk (hB.trans (Nat.mul_le_mul_left C hN))
  have scale (a : ℕ) : a ≤ a*n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left a (show 1 ≤ n from hn)
  calc
    _ ≤ 2*(d+1)*(κ*n + (C*n)*(3*κ) + C*κ*n) := by
      exact Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.add_le_add (scale κ) (Nat.mul_le_mul hq (by omega))) (hb.trans (scale _)))
    _ = _ := by ring

end Paper
