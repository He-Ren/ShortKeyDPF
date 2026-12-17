import ShiftWitness
import LiftBinomial
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
Finite existence of a constant-width family of overlapping groups.
We union bound the number of tables avoiding each labelled witness pair.
All counting is exact in ℕ, including the strict inequality that leaves
at least one table untouched.
-/
namespace LiftPIR
open Finset ShiftPIR
namespace Cover

theorem bernoulli (x y k : ℕ) :
    x^(k+1) + k * y * x^k ≤ x * (x+y)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ (x^(k+1) + k*y*x^k) * (x+y) := by
        apply (Nat.le_add_right _ (k*y*x^k*y)).trans
        exact le_of_eq (by ring)
      _ ≤ x * (x+y)^k * (x+y) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ (x+y) k, Nat.mul_assoc]

/-- K draws miss a fixed large set with probability at most one half. -/
theorem half {n k a : ℕ} (hk : 0 < k) (ha : a ≤ n) (hna : n ≤ k*a) :
    2 * (n-a)^k ≤ n^k := by
  by_cases hz : n-a = 0
  · rw [hz, zero_pow hk.ne', Nat.mul_zero]
    exact Nat.zero_le _
  let x := n-a
  have hx : x + a = n := Nat.sub_add_cancel ha
  have ht : x ≤ k*a := (Nat.sub_le _ _).trans hna
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  change x * (2*x^k) ≤ x * n^k
  calc
    _ = x^(k+1) + x*x^k := by ring
    _ ≤ x^(k+1) + k*a*x^k := Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
    _ ≤ x*(x+a)^k := bernoulli _ _ _
    _ = _ := by rw [hx]

abbrev Tape (s n d : ℕ) := Fin s → Fin d → Fin n
abbrev Obstruction (s n : ℕ) := Finset (Fin s) × Finset (Fin n)

variable {s n d t k : ℕ}

/-- Restrict the right-hand witness to exactly t missed positions. -/
def witnesses (s n t : ℕ) : Finset (Obstruction s n) :=
  univ ×ˢ powersetCard t univ

def blocks (k : ℕ) := Nat.clog 2 k + 7

theorem count_witnesses (hk : 0 < k) (ht : 0 < t)
    (hn : n ≤ k*t) (hs : s = 2*t+1) :
    (witnesses s n t).card < 2^(blocks k*t) := by
  have he : (witnesses s n t).card = 2^s * n.choose t := by
    simp [witnesses, card_product, card_powersetCard]
  have hp : 8*k ≤ 2^(3 + Nat.clog 2 k) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left 8 (Nat.le_pow_clog Nat.one_lt_two k)
  rw [he]
  calc
    _ ≤ 2^s * (2^(3 + Nat.clog 2 k))^t :=
      Nat.mul_le_mul_left _ ((choose_bound hk hn).trans (Nat.pow_le_pow_left hp _))
    _ = 2^(s + (3 + Nat.clog 2 k)*t) := by rw [Nat.pow_add 2 s, Nat.pow_mul]
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide)
      unfold blocks
      rw [Nat.add_mul, Nat.add_mul]
      omega

/-- d independent draws for one group: no restriction outside S. -/
def allowed (d : ℕ) (p : Obstruction s n) (i : Fin s) :
    Finset (Fin d → Fin n) :=
  Fintype.piFinset (fun _ => if i ∈ p.1 then univ \ p.2 else univ)

def failures (d t : ℕ) (p : Obstruction s n) : Finset (Tape s n d) :=
  if s < 2*p.1.card ∧ t ≤ p.2.card then
    Fintype.piFinset (allowed d p)
  else ∅

/-- The total multiplicity factor is 2^(⌈log₂ k⌉+7) per group in S. -/
theorem row_count (hk : 0 < k) (p : Obstruction s n)
    (hn : n ≤ k*p.2.card) (i : Fin s) :
    (allowed (k*blocks k) p i).card * (if i ∈ p.1 then 2^(blocks k) else 1) ≤
    n^(k*blocks k) := by
  unfold allowed
  rw [Fintype.card_piFinset]
  by_cases hi : i ∈ p.1
  · simp only [if_pos hi, card_sdiff (subset_univ _), card_univ, Fintype.card_fin,
      prod_const]
    rw [Nat.pow_mul, Nat.mul_comm, ← Nat.mul_pow, Nat.pow_mul]
    exact Nat.pow_le_pow_left (half hk (by simpa using card_le_univ p.2) hn) _
  · simp [hi]

theorem prod_mono {α : Type} (s : Finset α) (f g : α → ℕ) (h : ∀ a, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [prod_insert hx, prod_insert hx]
    exact Nat.mul_le_mul (h x) ih

theorem count_failures (hk : 0 < k) (hn : n ≤ k*t) (hst : s = 2*t+1)
    (p : Obstruction s n) :
    (failures (k*blocks k) t p).card * 2^(blocks k * t) ≤ (n^(k*blocks k))^s := by
  unfold failures
  split
  next hp =>
    have hts : t ≤ p.1.card := by omega
    have hnp := hn.trans (Nat.mul_le_mul_left k hp.2)
    have fac : 2^(blocks k * p.1.card) =
        ∏ i : Fin s, if i ∈ p.1 then 2^(blocks k) else 1 := by
      rw [prod_ite_mem, univ_inter, prod_const, Nat.pow_mul]
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left (blocks k) hts))).trans
    rw [fac, Fintype.card_piFinset, ← prod_mul_distrib]
    apply le_trans (prod_mono _ _ (fun _ => n^(k*blocks k)) (row_count hk p hnp))
    simp
  next =>
    simp

theorem count_union (hk : 0 < k) (hnp : 0 < n) (ht : 0 < t)
    (hn : n ≤ k*t) (hst : s = 2*t+1) :
    ((witnesses s n t).biUnion (failures (s := s) (n := n) (k*blocks k) t)).card <
      (univ : Finset (Tape s n (k*blocks k))).card := by
  let D := n^(k*blocks k)
  have hD : 0 < D^s := Nat.pow_pos (Nat.pow_pos hnp)
  have hp := count_witnesses hk ht hn hst
  have he : (univ : Finset (Tape s n (k*blocks k))).card = D^s := by
    simp only [D, card_univ, Tape, Fintype.card_fun, Fintype.card_fin]
  rw [he]
  let u := (witnesses s n t).biUnion (failures (k*blocks k) t)
  have h1 : u.card * 2^(blocks k * t) ≤ (witnesses s n t).card * D^s := by
    apply (Nat.mul_le_mul_right _ (card_biUnion_le (s := witnesses s n t)
      (t := failures (k*blocks k) t))).trans
    rw [sum_mul]
    apply le_trans (sum_le_sum (s := witnesses s n t) (fun p _ => count_failures hk hn hst p))
    simp [D]
  by_contra! h
  have hl := Nat.mul_le_mul_right (2^(blocks k * t)) h
  have hlt := Nat.mul_lt_mul_of_pos_left hp hD
  rw [Nat.mul_comm (D^s) (witnesses s n t).card] at hlt
  exact (Nat.not_lt.mpr (hl.trans h1)) hlt

/-- Deduplicating the draws recovers the actual group of positions. -/
def groups (f : Tape s n d) (i : Fin s) := univ.image (f i)

theorem groups_size (f : Tape s n d) (i : Fin s) :
    (groups f i).card ≤ d := by
  apply card_image_le.trans
  simp

theorem hit (f : Tape s n d)
    (hf : f ∉ (witnesses s n t).biUnion (failures d t)) (S : Finset (Fin s))
    (hS : s < 2*S.card) :
    (univ \ S.biUnion (groups f)).card < t := by
  by_contra! h
  obtain ⟨L,hL,he⟩ := exists_subset_card_eq h
  apply hf
  have hmem : (S,L) ∈ witnesses s n t :=
    mem_product.mpr ⟨mem_univ _,mem_powersetCard.mpr ⟨subset_univ _,he⟩⟩
  refine mem_biUnion.mpr ⟨(S,L),hmem,?_⟩
  unfold failures
  rw [if_pos (show s < 2*S.card ∧ t ≤ L.card from ⟨hS,he.ge⟩)]
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Fintype.mem_piFinset.mpr
  intro j
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hh
    apply (mem_sdiff.mp (hL hh)).2
    exact mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
  · simpa only [if_neg hi] using mem_univ (f i j)

theorem cover (f : Tape s n d) (hst : s = 2*t+1)
    (hf : f ∉ (witnesses s n t).biUnion (failures d t)) :
    Coverage (groups f) (3*t) := by
  intro S hS
  rw [Fintype.card_fin] at hS
  have h := hit f hf S hS
  have hs : S.card ≤ s := by simpa using card_le_univ S
  omega

end Cover

/-- For every fixed K choose d=K(⌈log₂ K⌉+7).  The resulting s=2t+1 groups
cover all but fewer than t positions in every strict majority. -/
theorem cover_width :
    ∀ K : ℕ, 6 < K → ∀ n : ℕ, K ≤ n →
      ∃ (t s : ℕ) (A : Fin s → Finset (Fin n)),
        0 < t ∧ K*(t-1) ≤ n ∧ s ≤ 2*t+1 ∧ Odd s ∧
        (∀ i, (A i).card ≤ K*Cover.blocks K) ∧ Coverage A (3*t) := by
  intro K hK n hn
  let t := n / K + 1
  have hk : 0 < K := by omega
  have hnp : 0 < n := by omega
  have ht : 0 < t := Nat.succ_pos _
  have hnt : n ≤ K*t := (Nat.lt_mul_div_succ n hk).le
  obtain ⟨f,_,hf⟩ := exists_mem_not_mem_of_card_lt_card
    (Cover.count_union hk hnp ht hnt rfl)
  refine ⟨t,2*t+1,Cover.groups f,ht,?_,le_rfl,⟨t,rfl⟩,
    Cover.groups_size f,Cover.cover f rfl hf⟩
  exact Nat.mul_div_le n K

theorem cover_exists :
    ∀ K : ℕ, 6 < K → ∃ d : ℕ, ∀ n : ℕ, K ≤ n →
      ∃ (t s : ℕ) (A : Fin s → Finset (Fin n)),
        0 < t ∧ K*(t-1) ≤ n ∧ s ≤ 2*t+1 ∧ Odd s ∧
        (∀ i, (A i).card ≤ d) ∧ Coverage A (3*t) := fun K hK =>
  ⟨K*Cover.blocks K,cover_width K hK⟩

end LiftPIR
