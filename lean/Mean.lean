import Fingerprint

/-! Exact rational averages of finite random tapes for the tree hybrids. -/
namespace TreePRG

noncomputable def avg {A : Type} [Fintype A] (f : A → ℚ) : ℚ :=
  (∑ x, f x) / (Fintype.card A : ℚ)

variable {A B : Type} [Fintype A] [Fintype B]

theorem avg_equiv (e : A ≃ B) (f : B → ℚ) :
    avg (fun a => f (e a)) = avg f := by
  unfold avg
  rw [e.sum_comp, Fintype.card_congr e]

private theorem sum_div_const (f : A → ℚ) (d : ℚ) :
    (∑ x, f x / d) = (∑ x, f x) / d := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem avg_prod (f : A × B → ℚ) :
    avg f = avg (fun a => avg (fun b => f (a, b))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, sum_div_const,
    div_div, mul_comm (Fintype.card A : ℚ)]

theorem avg_sub (f g : A → ℚ) :
    avg (fun a => f a - g a) = avg f - avg g := by
  unfold avg
  rw [Finset.sum_sub_distrib, sub_div]

theorem avg_const [Nonempty A] (x : ℚ) : avg (fun _ : A => x) = x := by
  have hp : 0 < (Fintype.card A : ℚ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ x hp.ne']

theorem avg_comm (f : A → B → ℚ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  unfold avg
  rw [sum_div_const, sum_div_const, div_div, div_div, Finset.sum_comm,
    mul_comm (Fintype.card A : ℚ)]

theorem avg_mono {f g : A → ℚ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a))
    (Nat.cast_nonneg _)

theorem abs_avg_le [Nonempty A] {f : A → ℚ} {ε : ℚ} (h : ∀ a, |f a| ≤ ε) :
    |avg f| ≤ ε := by
  rw [abs_le]
  exact ⟨(avg_const (A := A) (-ε)).symm.le.trans
           (avg_mono fun a => (abs_le.mp (h a)).1),
         (avg_mono (g := fun _ : A => ε) fun a => (abs_le.mp (h a)).2).trans
           (avg_const (A := A) ε).le⟩

end TreePRG
