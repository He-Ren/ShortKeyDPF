import ShiftWitness
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
An elementary forest bound for tied scores. Rank the pairs by distinct
natural numbers. For base |I|+3 the top offset at a tie separates two
vertices by a gap larger than all remaining edge lengths combined.
Pigeonholing a vacant interval lets us split the vertex set recursively.
-/
namespace ShiftPIR

open Finset

variable {X I : Type}

/-- Among |S|+1 pairwise disjoint intervals, one is unoccupied. -/
theorem vacant (S : Finset I) (r : I → ℚ) (a L : ℚ) (hp : 0 < L) :
    ∃ c : ℚ, a ≤ c ∧ c ≤ a + (S.card : ℚ) * L ∧
      ∀ i ∈ S, r i ≤ c + L → r i ≤ c := by
  let cut (n : Fin (S.card + 1)) := a + ((n.1 : ℕ) : ℚ) * L
  have bound (n : Fin (S.card + 1)) :
      a ≤ cut n ∧ cut n ≤ a + (S.card : ℚ) * L := by
    have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℚ) n.1) hp.le
    have h₂ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_lt_succ n.2) : (n.1 : ℚ) ≤ S.card) hp.le
    dsimp [cut]
    constructor <;> linarith
  by_contra h
  have hits (n : Fin (S.card + 1)) :
      ∃ i : ↥S, cut n < r i ∧ r i ≤ cut n + L := by
    by_contra nh
    refine h ⟨cut n, (bound n).1, (bound n).2, ?_⟩
    intro i hi e
    exact le_of_not_gt (fun hgt => nh ⟨⟨i, hi⟩, hgt, e⟩)
  choose f hf using hits
  have diff (m n : Fin (S.card + 1)) (hlt : m < n) : f m ≠ f n := by
    intro he
    have h₁ : (m.val : ℚ) + 1 ≤ n.val := by
      rw [← Nat.cast_succ]
      exact Nat.cast_le.mpr hlt
    have h₂ := mul_le_mul_of_nonneg_right h₁ hp.le
    have h₃ := (hf m).2
    rw [he] at h₃
    have h₄ := (hf n).1
    dsimp [cut] at h₃ h₄
    linarith
  have inj : Function.Injective f := by
    intro m n hmn
    rcases lt_trichotomy m n with hlt|he|hgt
    · exact (diff m n hlt hmn).elim
    · exact he
    · exact (diff n m hgt hmn.symm).elim
  have hc := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin, Fintype.card_coe] at hc
  omega

variable [Fintype I] [DecidableEq I] [DecidableEq X]

/-- A tied coordinate need not have exactly two maximizers. -/
def tie (b : I → X → ℚ) (r : I → ℚ) (S : Finset I) (p : X) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ r i + b i p = r j + b j p

def rankedOffsets (rank : I × X → ℕ) (i : I) (p : X) : ℚ :=
  ((Fintype.card I : ℚ) + 3) ^ rank (i, p)

/-- Delete one large tied coordinate and split the remaining ties into
two nonempty groups of vertices. -/
theorem split_ties (rank : I × X → ℕ) (inj : Function.Injective rank)
    (r : I → ℚ) (S : Finset I) (T : Finset X)
    (hn : T.Nonempty) (h : ∀ p ∈ T, tie (rankedOffsets rank) r S p) :
    ∃ p ∈ T, ∃ A : Finset I, A ⊆ S ∧ A.Nonempty ∧ (S \ A).Nonempty ∧
      ∀ q ∈ T.erase p, tie (rankedOffsets rank) r A q ∨
        tie (rankedOffsets rank) r (S \ A) q := by
  let b := rankedOffsets rank
  let E := (S ×ˢ T).filter (fun u => ∃ j ∈ S, u.1 ≠ j ∧
    r u.1 + b u.1 u.2 = r j + b j u.2)
  have hE : E.Nonempty := by
    obtain ⟨p, hp⟩ := hn
    obtain ⟨i, hi, j, hj, ne, e⟩ := h p hp
    exact ⟨(i,p), mem_filter.mpr ⟨mem_product.mpr ⟨hi, hp⟩, j, hj, ne, e⟩⟩
  obtain ⟨⟨i,p⟩, hip, hmax⟩ := exists_max_image E rank hE
  obtain ⟨hm, j, hj, hne, he⟩ := mem_filter.mp hip
  obtain ⟨hi, hp⟩ := mem_product.mp hm
  change i ≠ j at hne
  change r i + b i p = r j + b j p at he
  let B : ℚ := (Fintype.card I : ℚ) + 3
  have hb : 1 ≤ B := by
    have := Nat.cast_nonneg (α := ℚ) (Fintype.card I)
    dsimp [B]
    linarith
  have hb0 : 0 < B := by linarith
  let L := B ^ (rank (i,p) - 1)
  have hL : 0 < L := pow_pos hb0 _
  have lower (k : I) (q : X) (hk : (k,q) ∈ E) (ne : (k,q) ≠ (i,p)) :
      rank (k,q) < rank (i,p) := lt_of_le_of_ne (hmax _ hk) (fun e => ne (inj e))
  have small (k : I) (q : X) (hk : (k,q) ∈ E) (ne : (k,q) ≠ (i,p)) : b k q ≤ L :=
    pow_le_pow_right₀ hb (Nat.le_sub_one_of_lt (lower k q hk ne))
  have hjp : (j,p) ∈ E :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hj,hp⟩,i,hi,hne.symm,he.symm⟩
  have jne : (j,p) ≠ (i,p) := fun e => hne (congrArg Prod.fst e.symm)
  have hlow := lower j p hjp jne
  have top : b i p = L * B := by
    change B ^ rank (i,p) = B ^ (rank (i,p) - 1) * B
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  obtain ⟨c, hc1, hc2, free⟩ := vacant S r (r i) L hL
  have high : c < r j := by
    have hcard := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_univ S) : (S.card : ℚ) ≤ Fintype.card I) hL.le
    have sm := small j p hjp jne
    dsimp only [B] at top
    linarith
  let A := S.filter (fun k => r k ≤ c)
  refine ⟨p, hp, A, filter_subset _ _, ⟨i, mem_filter.mpr ⟨hi,hc1⟩⟩,
    ⟨j, mem_sdiff.mpr ⟨hj, fun hab => not_le_of_gt high (mem_filter.mp hab).2⟩⟩, ?_⟩
  intro q hq
  obtain ⟨hnep, hqt⟩ := mem_erase.mp hq
  obtain ⟨k, hk, l, hl, nkl, ekl⟩ := h q hqt
  change r k + b k q = r l + b l q at ekl
  have hkq : (k,q) ∈ E := mem_filter.mpr ⟨mem_product.mpr ⟨hk,hqt⟩,l,hl,nkl,ekl⟩
  have hlq : (l,q) ∈ E := mem_filter.mpr ⟨mem_product.mpr ⟨hl,hqt⟩,k,hk,nkl.symm,ekl.symm⟩
  have sk := small k q hkq (fun e => hnep (congrArg Prod.snd e))
  have sl := small l q hlq (fun e => hnep (congrArg Prod.snd e))
  have pk : 0 < b k q := pow_pos hb0 _
  have pl : 0 < b l q := pow_pos hb0 _
  by_cases kc : r k ≤ c
  · have lc := free l hl (by linarith)
    exact Or.inl ⟨k, mem_filter.mpr ⟨hk,kc⟩, l, mem_filter.mpr ⟨hl,lc⟩, nkl, ekl⟩
  · have lc : ¬ r l ≤ c := fun lle => kc (free k hk (by linarith))
    exact Or.inr ⟨k, mem_sdiff.mpr ⟨hk, fun he' => kc (mem_filter.mp he').2⟩,
      l, mem_sdiff.mpr ⟨hl, fun he' => lc (mem_filter.mp he').2⟩, nkl, ekl⟩

theorem ranked_bound (rank : I × X → ℕ) (inj : Function.Injective rank)
    (r : I → ℚ) (S : Finset I) (T : Finset X)
    (h : ∀ p ∈ T, tie (rankedOffsets rank) r S p) :
    T.card ≤ S.card - 1 := by
  classical
  induction T using Finset.strongInductionOn generalizing S with
  | _ T ih =>
    by_cases emp : T = ∅
    · simp [emp]
    have tpos := card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
    obtain ⟨p,hp,A,has,hna,hnb,split⟩ :=
      split_ties rank inj r S T (nonempty_iff_ne_empty.mpr emp) h
    let L := (T.erase p).filter (tie (rankedOffsets rank) r A)
    have ll : L ⊆ T.erase p := filter_subset _ _
    have strict (B : Finset X) (hh : B ⊆ T.erase p) : B ⊂ T := by
      apply (ssubset_iff_of_subset (hh.trans (erase_subset _ _))).mpr
      exact ⟨p, hp, fun e => (mem_erase.mp (hh e)).1 rfl⟩
    have h₁ := ih L (strict L ll) A (fun _ hh => (mem_filter.mp hh).2)
    have h₂ : ((T.erase p) \ L).card ≤ (S \ A).card - 1 := by
      refine ih _ (strict _ (fun _ hh => (mem_sdiff.mp hh).1)) (S \ A) ?_
      intro q hq
      obtain ⟨hqt,hql⟩ := mem_sdiff.mp hq
      exact (split q hqt).resolve_left (fun ht => hql (mem_filter.mpr ⟨hqt,ht⟩))
    have he := card_sdiff_add_card_eq_card ll
    rw [card_erase_of_mem hp] at he
    have hs := card_sdiff_add_card_eq_card has
    have hp₁ := card_pos.mpr hna
    have hp₂ := card_pos.mpr hnb
    omega

/-- Uniform offset existence for all active sets and rational scores. -/
theorem offsets (I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] :
    ∃ b : I → X → ℚ, ∀ (r : I → ℚ) (S : Finset I) (T : Finset X),
      (∀ p ∈ T, ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ r i + b i p = r j + b j p) →
      T.card ≤ S.card - 1 := by
  let rank (u : I × X) := ((Fintype.equivFin (I × X)) u).val
  have inj : Function.Injective rank := by
    intro i j h
    exact (Fintype.equivFin (I × X)).injective (Fin.ext h)
  exact ⟨rankedOffsets rank, ranked_bound rank inj⟩

end ShiftPIR
