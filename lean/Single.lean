import Focus
import Recoin
import Mix

/-! PRG distinguishers for each term of the joint privacy reduction. -/
noncomputable section
namespace CoinsProof
open NestedDPF NestedDPF.Tree NestedBridge NestedHybrid TreePRG

abbrev Letter (κ : ℕ) := Words (Tree.Word κ) (Tree.Word κ)
abbrev Choice (κ n : ℕ) := Attack (Root n × Bool) (Root κ) (Letter κ)
abbrev Request (κ n : ℕ) := Reduction (Msg (Root n) (Root κ)) (Root κ)
  (Letter κ) (Coins (Root κ))
abbrev Case (κ n : ℕ) := Choice κ n × Tape (Coins (Root κ))

variable {κ n : ℕ} (G : Expand κ) (zero : Root κ)
def engine (n : ℕ) := generator (tree n G leaf) (tree κ G leaf) zero
def draws (d : ℕ) (ads : List (Choice κ n)) :=
  trials d ads (pairs (finSpace (2^κ))) (zero, zero)

def tag (z : Case κ n) :
    NestedHybrid.Trial (Msg (Root n) (Root κ)) (Root κ) (Letter κ) (Coins (Root κ)) :=
  (⟨.inl z.1.x, .inl z.1.y, z.1.test⟩, z.2)

def center (d h : ℕ) (a : Choice κ n) : Request κ n :=
  front (engine G zero n) d h (.inl a.x) (.inl a.y) a.test
def link (d h : ℕ) (b : Bool) (j : ℕ) (a : Choice κ n) : Request κ n :=
  unlink (engine G zero n) d h j (.inl (if b then a.y else a.x)) a.test

def mixed (d : ℕ) (ads : List (Choice κ n)) (r : Choice κ n → Request κ n)
    (b : Bool) (e : Block κ) : ℚ :=
  meanList (draws zero d ads) (fun z => focus G (r z.1) z.2 b e)

theorem mixed_range (d : ℕ) (ads : List (Choice κ n)) (r : Choice κ n → Request κ n)
    (b : Bool) (e : Block κ) :
    0 ≤ mixed G zero d ads r b e ∧ mixed G zero d ads r b e ≤ 1 :=
  mean_range _ _ (fun _ => focus_range _ _ _ _ _)

def count (r : Choice κ n → Request κ n) (ts : List (Case κ n)) : ℤ :=
  total ts (fun z => NestedHybrid.gap (engine G zero n) (r z.1) z.2)

/-- No fixed value of a root, suffix, or fingerprint sample is hardwired
    in the two PRG tests. Every original tape keeps its multiplicity. -/
theorem scaled_count (hk : 0 < κ) (d i : ℕ) (hi : i ≤ d)
    (ads : List (Choice κ n)) (r : Choice κ n → Request κ n)
    (level : ℕ) (side : Side) (outer : Bool)
    (req : ∀ a, requests i level side (r a)) (fmt : ∀ a, sameFormat outer (r a)) :
    let ts := draws zero d ads
    (count G zero r ts : ℚ) / ts.length =
      ((if outer then n else κ : ℕ) : ℚ) *
      (TreePRG.gap G (mixed G zero d ads r false) - TreePRG.gap G (mixed G zero d ads r true)) := by
  intro ts
  unfold count
  rw [← mean_count]
  have res := fresh d i hi ads (pairs (finSpace (2^κ))) (zero, zero)
    (pairs_nodup _) (pairs_complete _)
    (fun a t => (NestedHybrid.gap (engine G zero n) (r a) t : ℚ))
  refine res.trans ?_
  have iden (a : Choice κ n) (t : Tape (Coins (Root κ))) :=
    focus_identity G zero hk _ t i level side outer (req a) (fmt a)
  simp only [engine, iden]
  rw [mean_mul, mean_sub, mean_gap, mean_gap]
  rfl

theorem count_bound (hk : 0 < κ) (d i : ℕ) (hi : i ≤ d)
    (ads : List (Choice κ n)) (r : Choice κ n → Request κ n)
    (level : ℕ) (side : Side) (outer : Bool)
    (req : ∀ a, requests i level side (r a)) (fmt : ∀ a, sameFormat outer (r a))
    (ε : ℚ) (bound : ∀ b, |TreePRG.gap G (mixed G zero d ads r b)| ≤ ε) :
    let ts := draws zero d ads
    |(count G zero r ts : ℚ) / ts.length| ≤ 2 * ((if outer then n else κ : ℕ) : ℚ) * ε := by
  intro ts
  rw [scaled_count G zero hk d i hi ads r level side outer req fmt, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  have sub : |TreePRG.gap G (mixed G zero d ads r false) -
      TreePRG.gap G (mixed G zero d ads r true)| ≤ ε + ε := by
    have a := abs_le.mp (bound false)
    have b := abs_le.mp (bound true)
    rw [abs_le]
    constructor <;> linarith
  apply le_trans (mul_le_mul_of_nonneg_left sub (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

theorem central_count (d h : ℕ) (ts : List (Case κ n)) :
    central (engine G zero n) d h (ts.map tag) = count G zero (center G zero d h) ts := by
  induction ts with
  | nil => rfl
  | cons z zs ih =>
    simp only [central, count, List.map_cons, total] at ih ⊢
    rw [ih]
    rfl

theorem arm_count (d h : ℕ) (ts : List (Case κ n)) (b : Bool) (j : ℕ) :
    arm (engine G zero n) d h (ts.map tag) b j = count G zero (link G zero d h b j) ts := by
  induction ts with
  | nil => rfl
  | cons z zs ih =>
    simp only [arm, count, List.map_cons, total] at ih ⊢
    rw [ih]
    cases b <;> rfl

end CoinsProof
