import Final
import Single
import Totals

/-!
All-but-one finite security theorem in terms of PRG tests only.
The challenges in the tests do not require running collision repair,
enumerating the support, or evaluating any party's key.
The hypothesis explicitly names the tests that must have small PRG advantage.
-/
noncomputable section
namespace CoinsProof
open NestedDPF NestedDPF.Tree NestedBridge NestedHybrid TreePRG
open Compressed CompressedGame
variable {κ n d : ℕ} (G : Expand κ) (zero : Root κ)

/-- Two tests for the central hybrid and four per replaced link. -/
def Bounds (d h : ℕ) (ads : List (Choice κ n)) (ε : ℚ) : Prop :=
  (∀ b, |TreePRG.gap G (mixed G zero d ads (center G zero d h) b)| ≤ ε) ∧
  (∀ v j, j < min d h → ∀ b,
    |TreePRG.gap G (mixed G zero d ads (link G zero d h v j) b)| ≤ ε)

theorem joint_bound (hk : 0 < κ) (d h : ℕ) (ok : h ≤ d+1) (ads : List (Choice κ n))
    (ε : ℚ) (prg : Bounds G zero d h ads ε) :
    let ts := draws zero d ads
    |(joint (engine G zero n) d h (ts.map tag) : ℚ) / ts.length| ≤
      (2 * n + 4 * (min d h : ℕ) * (κ : ℚ)) * ε := by
  intro ts
  have hc : |(central (engine G zero n) d h (ts.map tag) : ℚ) / ts.length| ≤ 2 * n * ε := by
    rw [central_count]
    exact count_bound G zero hk d 0 (by omega) ads (center G zero d h) d (needed h) true
      (fun a => front_request _ _ _ _ _ _)
      (fun a => central_outer _ _ _ _ _ _ _ _) ε prg.1
  have ha (v : Bool) (j : ℕ) (hj : j < min d h) :
      |(arm (engine G zero n) d h (ts.map tag) v j : ℚ) / ts.length| ≤ 2 * κ * ε := by
    rw [arm_count]
    exact count_bound G zero hk d (j+1) (by omega) ads (link G zero d h v j)
      (d-(j+1)) (needed (h-(j+1))) false
      (fun a => unlink_request _ _ _ _ hj _ _)
      (fun a => arm_inner _ _ _ _ _ _ hj _ _) ε (prg.2 v j hj)
  rw [hybrid_identity _ _ _ ok]
  exact combine_tests (min d h) _ _ _ _ ε n κ hc (ha false) (ha true)

abbrev Raw (κ n : ℕ) := Adversary (Root n) (Root κ) (Tree.Word κ) (Tree.Word κ)

def choose (d h : ℕ) (want : ℕ → Bool) (a : Raw κ n) : Choice κ n :=
  ⟨a.x, a.y, (project h want (adapt d want a)).test⟩

/-- Retain both the attacker's and the generator's random tapes. -/
theorem choices_eq (d h : ℕ) (want : ℕ → Bool) (xs : List (Raw κ n)) :
    draws zero d (xs.map (choose d h want)) =
    (experiment d xs (finSpace (2^κ)) zero).map (fun z => (choose d h want z.1, z.2)) := by
  simp only [draws, trials, experiment, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def]

theorem joint_raw (d h : ℕ) (want : ℕ → Bool) (missing : want h = false)
    (xs : List (Raw κ n)) :
    joint (engine G zero n) d h ((draws zero d (xs.map (choose d h want))).map tag) =
    total (experiment d xs (finSpace (2^κ)) zero) (fun z =>
      bit (NestedBridge.actual (tree n G leaf) (tree κ G leaf) d want z.1 z.2 z.1.x) -
      bit (NestedBridge.actual (tree n G leaf) (tree κ G leaf) d want z.1 z.2 z.1.y)) := by
  rw [choices_eq, List.map_map]
  generalize experiment d xs (finSpace (2^κ)) zero = ls
  have identity (a : Raw κ n) (t : Tape (Coins (Root κ))) (x : Root n × Bool) :
      (choose d h want a).test (hide h (full (engine G zero n) d (.inl x) t)) =
      NestedBridge.actual (tree n G leaf) (tree κ G leaf) d want a t x := by
    change (adapt d want a).test (coalition (skip h want)
      (hide h (full (engine G zero n) d (.inl x) t))) = _
    rw [coalition_projection _ _ missing]
    exact adapt_run _ _ _ _ _ _ _ _
  induction ls with
  | nil => rfl
  | cons z zs ih =>
    simp only [joint, List.map_cons, total] at ih ⊢
    rw [ih]
    simp only [Function.comp_def, tag, identity]
    rfl

variable {K : Type} [Field K] [Fintype K]
def attackers (d h : ℕ) (want : ℕ → Bool) (obs : List (Observer (Root n) (Root κ) K)) :=
  (rawObservers (@packBits κ d n) obs).map (choose d h want)

/-- Full finite reduction. The sole distinguishing hypotheses are the named
    PRG gaps in Bounds. The actual transmitted keys are identified in
    Verified.view_is_gen. The same generator uses the balanced low-bit leaf. -/
theorem security (hk : 0 < κ)
    (hK : Fintype.card K = 2 ^ Budget.fieldBits d κ n)
    (h : ℕ) (ok : h ≤ d + 1) (want : ℕ → Bool) (missing : want h = false)
    (obs : List (Observer (Root n) (Root κ) K)) (ε : ℚ)
    (prg : Bounds G zero d h (attackers d h want obs) ε) :
    let xs := runs d obs (finSpace (2^κ)) zero
    let diff := game (tree n G leaf) (tree κ G leaf) (packBits d n) d want
      (CW.encode (support G leaf d n)) xs
    0 < xs.length →
    |(diff : ℚ) / (xs.length * (Fintype.card K : ℚ))| ≤
      (2 * n + 4 * (min d h : ℕ) * (κ : ℚ)) * ε + 2 / (2 : ℚ)^κ := by
  intro xs diff hx
  have raw := joint_bound G zero hk d h ok _ ε prg
  dsimp only [attackers] at raw
  rw [joint_raw _ _ _ _ _ missing, raw_identity, choices_eq, List.length_map, raw_length,
    Nat.mul_comm, Nat.cast_mul] at raw
  have change := repair_loss (tree n G leaf) (tree κ G leaf) (packBits d n) d want
    (support G leaf d n) xs (Verified.covers G leaf d xs)
    (support_card G leaf d n) (κ := κ) le_rfl hK
  exact add_repair hx Fintype.card_pos change raw

end CoinsProof
