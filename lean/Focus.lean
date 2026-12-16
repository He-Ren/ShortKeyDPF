import PRG
import Coins
import Bridge

/-!
Fix all coins except a single challenge pair. The prefix selects the
messages and the suffix completes the test of the visible key. With
both fixed, one random tree level suffices for each signed PRG test.
-/

noncomputable section
namespace CoinsProof
open NestedDPF NestedDPF.Tree NestedBridge NestedHybrid TreePRG

variable {κ n : ℕ}

private def rightSide : Side → Bool
  | .left => false
  | .right => true

/-- Follow the given tape down to the unique request. The challenged pair
    of coins is skipped and replaced by the two-party reduction. -/
def focus (G : Expand κ) :
    Reduction (Msg (Root n) (Root κ)) (Root κ) (Words (Tree.Word κ) (Tree.Word κ))
      (Coins (Root κ)) → Tape (Coins (Root κ)) → Bool → Block κ → ℚ
  | .draw next, t, b => focus G (next (t 0)) (rest t) b
  | .ask _ role x y f, t, b =>
    match (if b then y else x) with
    | .inl (a, v) => reduction G (rightSide role) a v (fun s w => f s (.inl w) (rest t))
    | .inr a => reduction G (rightSide role) a true (fun s w => f s (.inr w) (rest t))

theorem focus_range (G : Expand κ)
    (r : Reduction (Msg (Root n) (Root κ)) (Root κ) (Words (Tree.Word κ) (Tree.Word κ))
      (Coins (Root κ))) (t : Tape (Coins (Root κ))) (b : Bool) (e : Block κ) :
    0 ≤ focus G r t b e ∧ focus G r t b e ≤ 1 := by
  induction r generalizing t with
  | draw next ih => exact ih (t 0) (rest t)
  | ask level role x y f =>
    rw [focus]
    cases (if b then y else x) <;> exact reduction_range G _ _ _ _ e

private theorem cast_bit (b : Bool) : (bit b : ℚ) = yes b := by
  cases b <;> simp [bit, yes]

private theorem pair_identity (G : Expand κ) (hk : 0 < κ) (side : Bool)
    (a a' : Root n) (v v' : Bool) (f : Root κ → Test κ) :
    avg (fun p : Coins (Root κ) =>
      ((bit (f (if side then p.2 else p.1) ((tree n G leaf).word a v p.1 p.2)) -
        bit (f (if side then p.2 else p.1) ((tree n G leaf).word a' v' p.1 p.2)) : ℤ) : ℚ)) =
      (n : ℚ) * (TreePRG.gap G (reduction G side a v f) -
        TreePRG.gap G (reduction G side a' v' f)) := by
  simp only [Int.cast_sub, cast_bit]
  rw [avg_sub, avg_prod, avg_prod]
  change accept G side a v f - accept G side a' v' f = _
  rw [mul_sub, ← scale, ← scale, ← single_key G hk, ← single_key G hk]
  ring

private theorem reset_tail {R : Type} (i : ℕ) (p : R) (t : Tape R) :
    rest (reset (i+1) p t) = reset i p (rest t) := by
  funext j
  simp [rest, reset]

/-- Conditional on a fixed prefix and suffix, the exact difference of the
    two acceptance probabilities equals the depth times the difference
    of two single-block PRG advantages. The common format ensures the
    same depth and the same ideal distribution in the two experiments. -/
theorem focus_identity (G : Expand κ) (zero : Root κ) (hk : 0 < κ)
    (r : Reduction (Msg (Root n) (Root κ)) (Root κ) (Words (Tree.Word κ) (Tree.Word κ))
      (Coins (Root κ))) (t : Tape (Coins (Root κ))) (i level : ℕ) (role : Side)
    (outer : Bool) (req : requests i level role r) (fmt : sameFormat outer r) :
    avg (fun p => (NestedHybrid.gap (generator (tree n G leaf) (tree κ G leaf) zero)
      r (reset i p t) : ℚ)) =
      ((if outer then n else κ : ℕ) : ℚ) *
        (TreePRG.gap G (focus G r t false) - TreePRG.gap G (focus G r t true)) := by
  induction i generalizing r t with
  | zero =>
    cases r with
    | draw => cases req
    | ask depth side x y f =>
      cases x with
      | inl x =>
        cases y with
        | inr => cases fmt
        | inl y =>
          change outer = true at fmt
          subst outer
          cases side
          · exact pair_identity G hk false x.1 y.1 x.2 y.2 (fun s w => f s (.inl w) (rest t))
          · exact pair_identity G hk true x.1 y.1 x.2 y.2 (fun s w => f s (.inl w) (rest t))
      | inr x =>
        cases y with
        | inl => cases fmt
        | inr y =>
          change outer = false at fmt
          subst outer
          cases side
          · exact pair_identity G hk false x y true true (fun s w => f s (.inr w) (rest t))
          · exact pair_identity G hk true x y true true (fun s w => f s (.inr w) (rest t))
  | succ i ih =>
    cases r with
    | ask => cases req
    | draw next =>
      have head (p : Coins (Root κ)) : reset (i+1) p t 0 = t 0 := by simp [reset]
      simp only [NestedHybrid.gap, run, head, reset_tail, focus]
      exact ih (next (t 0)) (rest t) (req (t 0)) (fmt (t 0))

end CoinsProof
