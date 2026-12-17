import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Point sharing to strict comparisons and closed intervals.

The numeric order on n-bit addresses is lexicographic order starting at
the most significant bit. Index k discards the k least significant bits.
Thus k = n - i is the block of prefix length i in the paper. Both the
point and the input of every local evaluation have that smaller domain.
-/

namespace PrefixFSS

abbrev Addr (n : ℕ) := Fin (2 ^ n)
abbrev Payload (ℓ : ℕ) := Fin ℓ → ZMod 2

variable {n ℓ : ℕ} {I : Type}

/-- The high n-k bits of an address. -/
def high (x : Addr n) (k : Fin n) : Addr (n - k.val) :=
  ⟨x.val / 2 ^ k.val, by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2)),
      Nat.pow_sub_mul_pow 2 k.isLt.le]
    exact x.isLt⟩

/-- Clear the last bit of the address supplied to the point generator. -/
def target (a : Addr n) (k : Fin n) : Addr (n - k.val) :=
  ⟨2 * ((high a k).val / 2), by have h := (high a k).isLt; omega⟩

/-- Even a zero payload gets its own independently keyed point. -/
def weight (a : Addr n) (v : Payload ℓ) (k : Fin n) : Payload ℓ :=
  if (high a k).val % 2 = 1 then v else 0

private theorem bit_step (x a : ℕ) (v : Payload ℓ) :
    (if x = 2 * (a / 2) then (if a % 2 = 1 then v else 0) else 0) =
      (if x < a then v else 0) - (if x / 2 < a / 2 then v else 0) := by
  by_cases h : x / 2 < a / 2
  · rw [if_pos h, if_pos (show x < a by omega), sub_self,
      if_neg (show x ≠ 2 * (a / 2) by omega)]
  rw [if_neg h, sub_zero]
  by_cases h' : x < a
  · rw [if_pos h', if_pos (show x = 2 * (a / 2) by omega),
      if_pos (show a % 2 = 1 by omega)]
  rw [if_neg h']
  by_cases he : x = 2 * (a / 2)
  · rw [if_pos he, if_neg (show a % 2 ≠ 1 by omega)]
  · rw [if_neg he]

/-- The comparison of successive prefixes changes exactly at a block
whose point matches and whose threshold bit is one. -/
theorem prefix_sum (a x : Addr n) (v : Payload ℓ) :
    (∑ k : Fin n, if high x k = target a k then weight a v k else 0) =
      if x < a then v else 0 := by
  let f := fun k : ℕ => if x.val / 2 ^ k < a.val / 2 ^ k then v else 0
  calc
    _ = ∑ k : Fin n, (f k.val - f (k.val + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f, Fin.ext_iff, weight, target, high, pow_succ, ← Nat.div_div_eq_div_mul]
      exact bit_step _ _ _
    _ = ∑ k ∈ Finset.range n, (f k - f (k + 1)) :=
      Fin.sum_univ_eq_sum_range (fun k => f k - f (k + 1)) n
    _ = f 0 - f n := Finset.sum_range_sub' f n
    _ = _ := by
      unfold f
      rw [Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt a.isLt, if_neg (lt_irrefl (0 : ℕ)),
        sub_zero, pow_zero, Nat.div_one, Nat.div_one]
      rfl

/-- The only interface needed for the reconstruction theorem.
Every generator is indexed by its own tape, with no distributional
restriction needed for deterministic correctness. -/
structure DPF (I : Type) (ℓ n : ℕ) where
  Key : Type
  Tape : Type
  gen : Addr n → Payload ℓ → Tape → I → Key
  eval : I → Key → Addr n → Payload ℓ

def DPF.Correct [Fintype I] (D : DPF I ℓ n) : Prop :=
  ∀ (a x : Addr n) (v : Payload ℓ) (r : D.Tape),
    (∑ p, D.eval p (D.gen a v r p) x) = if x = a then v else 0

variable (D : (k : Fin n) → DPF I ℓ (n - k.val))

def dcfGen (a : Addr n) (v : Payload ℓ) (r : ∀ k, (D k).Tape) (p : I) :
    ∀ k, (D k).Key :=
  fun k => (D k).gen (target a k) (weight a v k) (r k) p

def dcfEval (p : I) (K : ∀ k, (D k).Key) (x : Addr n) : Payload ℓ :=
  ∑ k, (D k).eval p (K k) (high x k)

theorem dcf_correct [Fintype I] (ok : ∀ k, (D k).Correct) (a x : Addr n)
    (v : Payload ℓ) (r : ∀ k, (D k).Tape) :
    (∑ p, dcfEval D p (dcfGen D a v r p) x) = if x < a then v else 0 := by
  unfold dcfEval dcfGen
  rw [Finset.sum_comm, ← prefix_sum]
  exact Finset.sum_congr rfl fun k _ => ok k _ _ _ _

/-- The extra point at b includes the right endpoint, even if b is the
largest address. The construction never needs to represent b+1. -/
theorem interval_correct [Fintype I] (ok : ∀ k, (D k).Correct)
    (E : DPF I ℓ n) (end_ok : E.Correct) (a b x : Addr n) (hab : a ≤ b)
    (v : Payload ℓ) (r s : ∀ k, (D k).Tape) (t : E.Tape) :
    (∑ p, (dcfEval D p (dcfGen D a v r p) x +
           dcfEval D p (dcfGen D b v s p) x + E.eval p (E.gen b v t p) x)) =
        if a ≤ x ∧ x ≤ b then v else 0 := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, dcf_correct D ok,
    dcf_correct D ok, end_ok]
  by_cases h : x < a
  · have h' := h.trans_le hab
    simp [h, h', not_le_of_gt h, ne_of_lt h']
    funext j
    exact ZModModule.add_self (v j)
  have ha := le_of_not_gt h
  rcases lt_trichotomy x b with h' | h' | h'
  · simp [h, h', ha, h'.le, ne_of_lt h']
  · simp [h, h', hab]
  · simp [h, h'.not_lt, not_le_of_gt h', ne_of_gt h']

variable {t : ℕ}

/-- Arbitrarily many points, including dummy points with zero payload.
Payloads at coinciding addresses combine by XOR. -/
theorem mpf_correct [Fintype I] (E : DPF I ℓ n) (ok : E.Correct)
    (a : Fin t → Addr n) (v : Fin t → Payload ℓ) (r : Fin t → E.Tape) (x : Addr n) :
    (∑ p, ∑ j, E.eval p (E.gen (a j) (v j) (r j) p) x) =
      ∑ j, if x = a j then v j else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => ok _ _ _ _

/-- Bin numbers start at zero. An input on a cut belongs to its right bin. -/
def bin (a : Fin t → Addr n) (x : Addr n) : Fin (t + 1) :=
  ⟨(Finset.univ.filter fun j => a j ≤ x).card, by
    apply Nat.lt_succ_of_le
    exact (Finset.card_filter_le _ _).trans (by simp)⟩

private theorem before_cut (a : Fin t → Addr n) (ha : StrictMono a)
    (x : Addr n) (j : Fin t) : x < a j ↔ bin a x ≤ j.castSucc := by
  let s := Finset.univ.filter fun i => a i ≤ x
  change x < a j ↔ s.card ≤ j.val
  constructor
  · intro h
    have sub : s ⊆ Finset.Iio j := by
      intro i hi
      exact Finset.mem_Iio.mpr (ha.lt_iff_lt.mp (((Finset.mem_filter.mp hi).2).trans_lt h))
    simpa only [Fin.card_Iio] using Finset.card_le_card sub
  · intro h
    by_contra! hx
    have sub : Finset.Iic j ⊆ s := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        (ha.monotone (Finset.mem_Iic.mp hi)).trans hx⟩
    have hk := Finset.card_le_card sub
    rw [Fin.card_Iic] at hk
    omega

private theorem telescope (w : Fin (t+1) → Payload ℓ) :
    (∑ j : Fin t, (w j.castSucc - w j.succ)) = w 0 - w (Fin.last t) := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
  exact (Fin.sum_univ_castSucc w).symm.trans (Fin.sum_univ_succ w)

/-- Telescoping through the cuts strictly to the right of the input. -/
private theorem bin_value (a : Fin t → Addr n) (ha : StrictMono a)
    (v : Fin (t+1) → Payload ℓ) (x : Addr n) :
    v (Fin.last t) + (∑ j : Fin t, if x < a j then v j.castSucc + v j.succ else 0) =
      v (bin a x) := by
  let r := bin a x
  let w := fun i : Fin (t + 1) => v (max r i)
  have step (j : Fin t) :
      (if x < a j then v j.castSucc + v j.succ else 0) = w j.castSucc - w j.succ := by
    have cut : x < a j ↔ r ≤ j.castSucc := before_cut a ha x j
    by_cases h : r ≤ j.castSucc
    · have hs := h.trans (Fin.castSucc_lt_succ j).le
      rw [if_pos (cut.mpr h)]
      dsimp only [w]
      rw [max_eq_right h, max_eq_right hs, sub_eq_add_neg]
      congr 1
      funext i
      exact (ZMod.neg_eq_self_mod_two (v j.succ i)).symm
    · have hs : j.succ ≤ r := Nat.lt_of_not_ge (show ¬ r.val ≤ j.val from h)
      rw [if_neg (mt cut.mp h)]
      dsimp only [w]
      rw [max_eq_left (le_of_not_ge h), max_eq_left hs, sub_self]
  have first : w 0 = v r := by
    exact congrArg v (max_eq_left (Fin.zero_le r))
  have last : w (Fin.last t) = v (Fin.last t) :=
    congrArg v (max_eq_right (Fin.le_last r))
  simp_rw [step]
  rw [telescope, first, last, add_comm, sub_add_cancel]

/-- A sharing of the last bin value plus one comparison per public slot.
The only hypothesis on the last-bin shares for correctness is their XOR. -/
theorem bins_correct [Fintype I] (ok : ∀ k, (D k).Correct)
    (a : Fin t → Addr n) (ha : StrictMono a) (v : Fin (t+1) → Payload ℓ)
    (lastShare : I → Payload ℓ) (hs : ∑ p, lastShare p = v (Fin.last t))
    (r : Fin t → ∀ k, (D k).Tape) (x : Addr n) :
    (∑ p, (lastShare p + ∑ j : Fin t, dcfEval D p
      (dcfGen D (a j) (v j.castSucc + v j.succ) (r j) p) x)) = v (bin a x) := by
  rw [Finset.sum_add_distrib, hs, Finset.sum_comm]
  simp_rw [dcf_correct D ok]
  exact bin_value a ha v x

end PrefixFSS

#print axioms PrefixFSS.prefix_sum
#print axioms PrefixFSS.dcf_correct
#print axioms PrefixFSS.interval_correct
#print axioms PrefixFSS.mpf_correct
#print axioms PrefixFSS.bins_correct
