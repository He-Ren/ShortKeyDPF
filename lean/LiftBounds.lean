import Lift

/-!
Parameter recurrence for full-threshold PIR in integer arithmetic.
For m = 2 + d parties, the short-query assertion uses q ≤ C n and
B^k ≤ C 2^n for any fixed k ≥ 1. The constants do not depend on n.
-/
noncomputable section
namespace LiftPIR

abbrev Bits (n : ℕ) := Fin n → Bit

/-- d counts successive server splits. -/
def Retained : ℕ → Type
  | 0 => Unit
  | d+1 => Option (Retained d)

instance retainedFT : (d : ℕ) → Fintype (Retained d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 =>
    letI := retainedFT d
    inferInstanceAs (Fintype (Option (Retained d)))

theorem parties (d : ℕ) : Fintype.card (Slots (Retained d)) = d + 2 := by
  induction d with
  | zero =>
    change Fintype.card (Option Unit) = 2
    rw [Fintype.card_option, Fintype.card_unit]
  | succ d ih =>
    change Fintype.card (Option (Slots (Retained d))) = d+1+2
    rw [Fintype.card_option, ih]

def Available (d n q b : ℕ) : Prop :=
  ∃ (R B : Type) (_fr : Fintype R) (fb : Fintype B),
    Nonempty R ∧ Nonempty B ∧ @Fintype.card B fb = b ∧
    Nonempty (@Scheme (Bits n) (Retained d) (Bits q) R B (retainedFT d) fb)

def Short (d : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ C : ℕ, 0 < C ∧
    ∀ n : ℕ, 0 < n → ∃ q b : ℕ, n ≤ q ∧ q ≤ C*n ∧ b^k ≤ C*2^n ∧ Available d n q b

variable {d n q b u j : ℕ}

theorem bits_card (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

def padBits (h : q ≤ u) : Pad (Bits q) (Bits u) where
  put v i := if hi : i.val < q then v ⟨i.val, hi⟩ else 0
  read w i := w (Fin.castLE h i)
  cancel v := by
    ext i
    simp

/-- The exact query and response lengths in a split. -/
theorem split_available (P : Available d n q b) (L : Available 0 q u j)
    (h : q ≤ u) : Available (d+1) n u (b*j) := by
  classical
  obtain ⟨R,B,fR,fB,hR,hB,cB,⟨p⟩⟩ := P
  obtain ⟨S,J,fS,fJ,hS,hJ,cJ,⟨l⟩⟩ := L
  letI := fR
  letI := fB
  letI := fS
  letI := fJ
  refine ⟨R × S, B × J, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rw [Fintype.card_prod, cB, cJ]
  · exact ⟨p.splitServer l (padBits h) (Classical.choice hJ)⟩

/-- Taking an integer root loses at most the whole constant. -/
theorem root_bound {a c k t : ℕ} (hc : 0 < c) (hk : 0 < k)
    (h : a^k ≤ c * t^k) : a ≤ c*t := by
  have hpow : c ≤ c^k := by
    simpa only [pow_one] using Nat.pow_le_pow_right hc (show 1 ≤ k from hk)
  have ha : a ^ k ≤ (c*t)^k := by
    rw [Nat.mul_pow]
    exact h.trans (Nat.mul_le_mul_right _ hpow)
  by_contra hle
  exact (Nat.not_lt.mpr ha) (Nat.pow_lt_pow_left (Nat.lt_of_not_ge hle) hk.ne')

/-- The recursive step uses 2k and 2kC as the outer and inner inverse exponents. -/
theorem exponent_step {k C D : ℕ} (hC : 0 < C) (hD : 0 < D)
    (hq : q ≤ C*n) (hb : b^(2*k) ≤ C*2^n) (hj : j^(2*k*C) ≤ D*2^q) :
    (b*j)^k ≤ (C*D)*2^n := by
  have hj' : (j^(2*k))^C ≤ D*(2^n)^C := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm n C]
    exact hj.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hq))
  have hj'' : j^(2*k) ≤ D*2^n := root_bound hD hC hj'
  have h : ((b*j)^k)^2 ≤ (C*D)*(2^n)^2 := by
    rw [← Nat.pow_mul, Nat.mul_comm k 2, Nat.mul_pow]
    exact (Nat.mul_le_mul hb hj'').trans_eq (by ring)
  exact root_bound (Nat.mul_pos hC hD) (by decide) h

theorem more (base : Short 0) (old : Short d) : Short (d+1) := by
  intro k hk
  obtain ⟨C,hC,P⟩ := old (2*k) (Nat.mul_pos (by decide) hk)
  obtain ⟨D,hD,L⟩ := base (2*k*C) (Nat.mul_pos (Nat.mul_pos (by decide) hk) hC)
  refine ⟨C*D,Nat.mul_pos hC hD,?_⟩
  intro n hn
  obtain ⟨q,b,hnq,hq,hb,pr⟩ := P n hn
  obtain ⟨u,j,hqu,hu,hj,inr⟩ := L q (hn.trans_le hnq)
  refine ⟨u,b*j,hnq.trans hqu,?_,exponent_step hC hD hq hb hj,split_available pr inr hqu⟩
  exact (hu.trans (Nat.mul_le_mul_left D hq)).trans_eq (by ring)

/-- An arbitrary number of iterations. -/
theorem arbitrarily_many (base : Short 0) (d : ℕ) : Short d := by
  induction d with
  | zero => exact base
  | succ _ ih => exact more base ih

end LiftPIR
