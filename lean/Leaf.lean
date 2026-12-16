import Mean
import Tree

namespace TreePRG
open NestedDPF

def leaf {κ : ℕ} (s : Root κ) : Bool := s.val % 2 == 1

private def xorPerm (b : Bool) : Bool ≃ Bool where
  toFun x := b ^^ x
  invFun x := b ^^ x
  left_inv := by intro x; cases b <;> cases x <;> rfl
  right_inv := by intro x; cases b <;> cases x <;> rfl

/-- The last bit of a uniformly sampled nonempty root is a uniform bit,
    even after adding a fixed output correction. -/
theorem leaf_avg {κ : ℕ} (hk : 0 < κ) (b : Bool) (f : Bool → ℚ) :
    avg (fun s : Root κ => f (b ^^ leaf s)) = avg f := by
  cases κ with
  | zero => omega
  | succ n =>
    let e : Root n × Fin 2 ≃ Root (n+1) :=
      finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)
    have low (s : Root n) (i : Fin 2) : leaf (e (s, i)) = finTwoEquiv i := by
      have two : ∀ j : Fin 2, (j.val % 2 == 1) = finTwoEquiv j := by decide
      change ((finProdFinEquiv (s, i)).val % 2 == 1) = finTwoEquiv i
      rw [finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left]
      exact two i
    have uniform : avg (fun i => f (b ^^ finTwoEquiv i)) = avg f :=
      avg_equiv (finTwoEquiv.trans (xorPerm b)) f
    rw [← avg_equiv e, avg_prod]
    simp only [low, uniform, avg_const]

end TreePRG
