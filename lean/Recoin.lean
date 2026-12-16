import Coins
import Bridge

/-! Resampling any one used coordinate of the nested generator's finite tape. -/

noncomputable section
namespace CoinsProof
open NestedHybrid NestedDPF TreePRG

theorem pairs_nodup {S : Type} (space : SeedSpace S) :
    (NestedBridge.pairs space).Nodup := by
  exact space.distinct.product space.distinct

theorem pairs_complete {S : Type} (space : SeedSpace S) (p : S × S) :
    p ∈ NestedBridge.pairs space := by
  exact List.mem_flatMap.mpr ⟨p.1, space.complete p.1,
    List.mem_map.mpr ⟨p.2, space.complete p.2, rfl⟩⟩

private theorem flat_sum {X Y : Type} (xs : List X) (g : X → List Y) (f : Y → ℚ) :
    ((xs.flatMap g).map f).sum = (xs.map (fun x => ((g x).map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

private def push {R : Type} (p : R) (t : Tape R) : Tape R :=
  fun j => match j with | 0 => p | i+1 => t i

private theorem reset_head {R : Type} (r p : R) (t : Tape R) :
    reset 0 p (push r t) = push p t := by
  funext j
  cases j <;> rfl

private theorem reset_tail {R : Type} (r p : R) (t : Tape R) (i : ℕ) :
    reset (i+1) p (push r t) = push r (reset i p t) := by
  funext j
  cases j <;> simp [reset, push]

private theorem repeat_mean {R : Type} [Fintype R] (coins : List R) (pad : R)
    (nd : coins.Nodup) (all : ∀ x, x ∈ coins) (f : R → ℚ) :
    (coins.map f).sum = (coins.map (fun _ => avg f)).sum := by
  classical
  letI : Nonempty R := ⟨pad⟩
  have univ : coins.toFinset = Finset.univ := by
    ext x
    simp [all x]
  have card : 0 < (Fintype.card R : ℚ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card R)
  rw [← List.sum_toFinset _ nd, ← List.sum_toFinset _ nd, univ, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, avg, ← mul_div_assoc, mul_div_cancel_left₀ _ card.ne']

private theorem fresh_tapes {R : Type} [Fintype R] (n i : ℕ) (hi : i < n)
    (coins : List R) (pad : R) (nd : coins.Nodup) (all : ∀ x, x ∈ coins)
    (f : Tape R → ℚ) :
    ((tapes coins pad n).map f).sum =
      ((tapes coins pad n).map (fun t => avg (fun p => f (reset i p t)))).sum := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    let ts := tapes coins pad n
    change ((coins.flatMap (fun r => ts.map (push r))).map f).sum =
      ((coins.flatMap (fun r => ts.map (push r))).map
        (fun t => avg (fun p => f (reset i p t)))).sum
    rw [flat_sum, flat_sum]
    simp only [List.map_map, Function.comp_def]
    cases i with
    | zero =>
      simp only [reset_head]
      suffices ∀ ys : List (Tape R),
          (coins.map (fun r => (ys.map (fun t => f (push r t))).sum)).sum =
          (coins.map (fun _ => (ys.map (fun t => avg (fun p => f (push p t)))).sum)).sum
          from this ts
      intro ys
      induction ys with
      | nil => rfl
      | cons t ys hys =>
        simp only [List.map_cons, List.sum_cons, List.sum_map_add]
        rw [hys, repeat_mean coins pad nd all (fun p => f (push p t))]
    | succ i =>
      simp only [reset_tail]
      have same (r : R) := ih i (Nat.lt_of_succ_lt_succ hi) (fun t => f (push r t))
      simp only [ts, same]

/-- The outer attacker's tape and every other generator coordinate stay
    fixed in the inner average. No independence of the final views is used. -/
theorem fresh {M S C R : Type} [Fintype R] (d i : ℕ) (hi : i ≤ d)
    (ads : List (Attack M S C)) (coins : List R) (pad : R)
    (nd : coins.Nodup) (all : ∀ x, x ∈ coins)
    (f : Attack M S C → Tape R → ℚ) :
    meanList (trials d ads coins pad) (fun z => f z.1 z.2) =
      meanList (trials d ads coins pad) (fun z => avg (fun p => f z.1 (reset i p z.2))) := by
  unfold meanList trials
  rw [flat_sum, flat_sum]
  have same (a : Attack M S C) :=
    fresh_tapes (d+1) i (Nat.lt_succ_of_le hi) coins pad nd all (f a)
  simp only [List.map_map, Function.comp_def, same]

end CoinsProof
