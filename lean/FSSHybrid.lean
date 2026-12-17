import Mean
import Mathlib.Algebra.Order.Ring.Abs

/-!
Independent repetition of finite key experiments. A sample can be a packet
of bits or an entire tuple of party keys. The final deterministic projection
may filter the selected parties and serialize the result in any fixed order.
Only the explicitly embedded tests enter the single-layer hypotheses.
-/
noncomputable section
namespace FSSHybrid
open TreePRG

variable {V A : Type}

/-- A finite uniform tape followed by an arbitrary sampling function.
The tape type may vary from one layer or challenge world to the next. -/
structure Draw (V : Type) where
  Tape : Type
  finite : Fintype Tape
  live : Nonempty Tape
  sample : Tape → V

def uniform {R : Type} [Fintype R] [Nonempty R] (sample : R → V) : Draw V :=
  ⟨R, inferInstance, inferInstance, sample⟩

def mean (d : Draw V) (t : V → ℚ) : ℚ :=
  @avg d.Tape d.finite (fun r => t (d.sample r))

/-- Each cons cell averages over a new tape, independently of all others. -/
def product : List (Draw V) → (List V → ℚ) → ℚ
  | [], t => t []
  | d :: ds, t => mean d (fun x => product ds (fun xs => t (x :: xs)))

def IsTest (t : A → ℚ) : Prop := ∀ x, 0 ≤ t x ∧ t x ≤ 1

theorem mean_range (d : Draw V) {t : V → ℚ} (h : IsTest t) :
    0 ≤ mean d t ∧ mean d t ≤ 1 := by
  letI := d.finite
  letI := d.live
  unfold mean
  exact ⟨(avg_const (A := d.Tape) 0).symm.le.trans
    (avg_mono fun r => (h (d.sample r)).1),
    (avg_mono (g := fun _ : d.Tape => 1) fun r => (h (d.sample r)).2).trans
      (avg_const (A := d.Tape) 1).le⟩

theorem product_range (ds : List (Draw V)) {t : List V → ℚ} (h : IsTest t) :
    0 ≤ product ds t ∧ product ds t ≤ 1 := by
  induction ds generalizing t with
  | nil => exact h []
  | cons d ds ih =>
    rw [product]
    apply mean_range
    intro x
    exact ih (fun xs => h (x :: xs))

/-- The only input is a single challenge view. The test samples the two
surrounding blocks on fresh tapes and retains their original order. -/
def embed (pre post : List (Draw V)) (t : List V → ℚ) (v : V) : ℚ :=
  product pre fun xs => product post fun ys => t (xs ++ v :: ys)

theorem embed_range (pre post : List (Draw V)) {t : List V → ℚ} (h : IsTest t) :
    IsTest (embed pre post t) := by
  intro v
  exact product_range pre fun xs => product_range post fun ys => h (xs ++ v :: ys)

private theorem mean_comm (a b : Draw V) (f : V → V → ℚ) :
    mean a (fun x => mean b (f x)) = mean b (fun y => mean a (fun x => f x y)) :=
  @avg_comm a.Tape b.Tape a.finite b.finite (fun r s => f (a.sample r) (b.sample s))

/-- Cutting the joint experiment at any position gives exactly the
single-layer experiment with the embedded test. -/
theorem cut (pre post : List (Draw V)) (d : Draw V) (t : List V → ℚ) :
    product (pre ++ d :: post) t = mean d (embed pre post t) := by
  induction pre generalizing t with
  | nil => rfl
  | cons a pre ih =>
    rw [List.cons_append, product]
    simp only [ih]
    rw [mean_comm a d (fun x => embed pre post (fun xs => t (x :: xs)))]
    rfl

structure Layer (V : Type) where
  left : Draw V
  right : Draw V
  error : ℚ

/-- The hypothesis is restricted to the reduction at each cut. The prefix
has already switched to the right world. The suffix is still on the left. -/
def LocalBound (layers : List (Layer V)) (t : List V → ℚ) : Prop :=
  ∀ (pre : List (Layer V)) (l : Layer V) (post : List (Layer V)),
    layers = pre ++ l :: post →
    let s := embed (pre.map Layer.right) (post.map Layer.left) t
    IsTest s → |mean l.left s - mean l.right s| ≤ l.error

private theorem telescope (layers : List (Layer V)) (t : List V → ℚ)
    (ht : IsTest t) (h : LocalBound layers t) (pre rest : List (Layer V))
    (split : layers = pre ++ rest) :
    |product (pre.map Layer.right ++ rest.map Layer.left) t -
      product (layers.map Layer.right) t| ≤ (rest.map Layer.error).sum := by
  induction rest generalizing pre with
  | nil => simp [split]
  | cons l post ih =>
    have step :
        |product (pre.map Layer.right ++ l.left :: post.map Layer.left) t -
          product (pre.map Layer.right ++ l.right :: post.map Layer.left) t| ≤ l.error := by
      rw [cut, cut]
      exact h pre l post split (embed_range _ _ ht)
    have tail := ih (pre ++ [l]) (by simpa using split)
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append] at tail
    rw [List.map_cons, List.map_cons, List.sum_cons]
    exact (abs_sub_le _ _ _).trans (add_le_add step tail)

/-- Privacy of the actual joint game after projection. The test can use any
rational acceptance probabilities. No independence is required of its output. -/
theorem hybrid (layers : List (Layer V)) (project : List V → A) (test : A → ℚ)
    (ht : IsTest test) (h : LocalBound layers (test ∘ project)) :
    |product (layers.map Layer.left) (test ∘ project) -
      product (layers.map Layer.right) (test ∘ project)| ≤
      (layers.map Layer.error).sum := by
  exact telescope layers (test ∘ project) (fun xs => ht (project xs)) h [] layers rfl

/-- Both samplers use the same tape within a fixed world. A bad event may
overestimate the disagreement set. Different layers have separate tapes. -/
structure Repair (V : Type) where
  Tape : Type
  finite : Fintype Tape
  live : Nonempty Tape
  raw : Bool → Tape → V
  fixed : Bool → Tape → V
  bad : Bool → Tape → Bool
  same : ∀ b r, bad b r = false → fixed b r = raw b r
  error : ℚ

namespace Repair

def before (l : Repair V) (b : Bool) : Draw V := ⟨l.Tape, l.finite, l.live, l.raw b⟩
def after (l : Repair V) (b : Bool) : Draw V := ⟨l.Tape, l.finite, l.live, l.fixed b⟩

def badProb (l : Repair V) (b : Bool) : ℚ :=
  @avg l.Tape l.finite (fun r => if l.bad b r then 1 else 0)

def challenge (l : Repair V) : Layer V := ⟨l.before false, l.before true, l.error⟩

def changeAt (b : Bool) (l : Repair V) : Layer V :=
  ⟨l.after b, l.before b, l.badProb b⟩

/-- Bound the change in expectation by the probability of a bad tape,
without relying on independence of this event and the observed packet. -/
theorem change_bound (l : Repair V) (b : Bool) (t : V → ℚ) (ht : IsTest t) :
    |mean (l.after b) t - mean (l.before b) t| ≤ l.badProb b := by
  letI := l.finite
  change |avg (fun r => t (l.fixed b r)) - avg (fun r => t (l.raw b r))| ≤
    avg (fun r => if l.bad b r then 1 else 0)
  rw [abs_sub_le_iff]
  constructor
  all_goals
    rw [← avg_sub]
    apply avg_mono
    intro r
    cases hb : l.bad b r with
    | false => simp [l.same b r hb]
    | true =>
      simp only [if_true]
      have hf := ht (l.fixed b r)
      have hr := ht (l.raw b r)
      linarith

end Repair

/-- For either challenge world, repair costs at most the sum of the
individual bad probabilities, even after joint filtering and testing. -/
theorem coupling (layers : List (Repair V)) (b : Bool) (project : List V → A)
    (test : A → ℚ) (ht : IsTest test) :
    |product (layers.map (fun l => l.after b)) (test ∘ project) -
      product (layers.map (fun l => l.before b)) (test ∘ project)| ≤
      (layers.map (fun l => l.badProb b)).sum := by
  have h : LocalBound (layers.map (Repair.changeAt b)) (test ∘ project) := by
    intro pre c post eq
    have mem : c ∈ layers.map (Repair.changeAt b) := by simp [eq]
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp mem
    exact l.change_bound b _
  simpa only [List.map_map, Function.comp_def, Repair.changeAt] using
    hybrid (layers.map (Repair.changeAt b)) project test ht h

/-- The security reductions only sample *unrepaired* surrounding layers.
The real game pays a separate statistical error in each challenge world. -/
theorem repaired (layers : List (Repair V)) (project : List V → A)
    (test : A → ℚ) (ht : IsTest test)
    (h : LocalBound (layers.map Repair.challenge) (test ∘ project)) :
    |product (layers.map (fun l => l.after false)) (test ∘ project) -
      product (layers.map (fun l => l.after true)) (test ∘ project)| ≤
      (layers.map (fun l => l.badProb false)).sum +
      (layers.map Repair.error).sum +
      (layers.map (fun l => l.badProb true)).sum := by
  have left := coupling layers false project test ht
  have right := coupling layers true project test ht
  rw [abs_sub_comm] at right
  have middle :
      |product (layers.map (fun l => l.before false)) (test ∘ project) -
        product (layers.map (fun l => l.before true)) (test ∘ project)| ≤
      (layers.map Repair.error).sum := by
    simpa only [List.map_map, Function.comp_def, Repair.challenge] using
      hybrid (layers.map Repair.challenge) project test ht h
  exact (abs_sub_le _ _ _).trans
    (add_le_add ((abs_sub_le _ _ _).trans (add_le_add left middle)) right)

private theorem sum_bound {X : Type 1} (xs : List X) (f : X → ℚ) (c : ℚ)
    (h : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ (xs.length : ℚ) * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm (_ * c)]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- A uniform per-layer bound for independent repetition with no repair. -/
theorem hybrid_uniform (layers : List (Layer V)) (project : List V → A)
    (test : A → ℚ) (ht : IsTest test) (h : LocalBound layers (test ∘ project))
    (δ : ℚ) (bound : ∀ l ∈ layers, l.error ≤ δ) :
    |product (layers.map Layer.left) (test ∘ project) -
      product (layers.map Layer.right) (test ∘ project)| ≤ (layers.length : ℚ) * δ :=
  (hybrid layers project test ht h).trans (sum_bound _ _ _ bound)

/-- If each layer has raw security cost at most δ and a repair probability
at most η on either side, the two-sided loss is at most n(δ + 2η). -/
theorem repaired_uniform (layers : List (Repair V)) (project : List V → A)
    (test : A → ℚ) (ht : IsTest test)
    (h : LocalBound (layers.map Repair.challenge) (test ∘ project))
    (δ η : ℚ) (bound : ∀ l ∈ layers, l.error ≤ δ)
    (bad : ∀ b, ∀ l ∈ layers, l.badProb b ≤ η) :
    |product (layers.map (fun l => l.after false)) (test ∘ project) -
      product (layers.map (fun l => l.after true)) (test ∘ project)| ≤
      (layers.length : ℚ) * (δ + 2 * η) := by
  apply (repaired layers project test ht h).trans
  have side (b : Bool) := sum_bound layers (fun l => l.badProb b) η (bad b)
  have base := sum_bound layers Repair.error δ bound
  apply (add_le_add (add_le_add (side false) base) (side true)).trans
  exact le_of_eq (by ring)

end FSSHybrid

#print axioms FSSHybrid.embed_range
#print axioms FSSHybrid.cut
#print axioms FSSHybrid.hybrid
#print axioms FSSHybrid.Repair.change_bound
#print axioms FSSHybrid.coupling
#print axioms FSSHybrid.repaired
#print axioms FSSHybrid.hybrid_uniform
#print axioms FSSHybrid.repaired_uniform
