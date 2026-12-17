import RootWork
import EdgeStretch

/-!
Finite operation schedules for Algorithm 2. Count calls to the two-child
generator and field multiply-add steps separately. The full scan keeps one
record per input, including repeated words. It does not deduplicate, stop
at the first match or reuse the dealer's support across different queries.
-/
noncomputable section
namespace RootCost
open NestedDPF NestedDPF.Tree Compressed RootWork
open scoped Classical

variable {κ d n t : ℕ} (G : Expand κ) (H : Root κ → Bool)
variable {K : Type} [Field K]

/-- Process the low coefficient last. One field multiply-add per bit,
including the top bit with initial accumulator zero. -/
def horner (z : K) : (T : ℕ) → CW.Word T → K × ℕ
  | 0, _ => (0, 0)
  | T+1, w =>
    let a := horner z T (fun i => w i.succ)
    ((if w 0 then 1 else 0) + a.1 * z, a.2 + 1)

theorem horner_spec (z : K) (T : ℕ) (w : CW.Word T) :
    horner z T w = (CW.hash w z, T) := by
  induction T with
  | zero => simp [horner, CW.hash, CW.poly]
  | succ T ih =>
    rw [horner, ih]
    simp only [CW.hash, CW.poly, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
    rw [Fin.sum_univ_succ]
    simp [Finset.sum_mul, pow_succ, mul_assoc]

/-- Build the complete table once using the actual raw generator trace. -/
def buildCalls (d n : ℕ) :=
  ∑ v : Input d κ n, (RootWork.raw G H v).2.length

theorem build_calls (d n : ℕ) :
    buildCalls G H d n = 2 ^ source d κ n * (2 * (n + d * κ)) := by
  simp only [buildCalls, (raw_calls G H _).2, Finset.sum_const, Finset.card_univ,
    input_card, smul_eq_mul]

variable [Fintype K]

/-- The dealer builds the table separately from the real input. It hashes
both arguments at each pair in the full grid and hashes the chosen word
once again to form the outgoing tag. -/
def dealer (u : Input d κ n) (z : K) : ℕ × ℕ :=
  let w := asWord G H u
  let z' := CW.repair (support G H d n) w z
  ((RootWork.raw G H u).2.length + buildCalls G H d n,
   (∑ p ∈ checks d κ n K, ((horner p.2 _ (asWord G H p.1)).2 +
      (horner p.2 _ w).2)) + (horner z' _ w).2)

theorem dealer_cost (u : Input d κ n) (z : K) (hK : Fintype.card K = 2^t) :
    dealer G H u z =
      ((2^source d κ n + 1) * (2 * (n + d * κ)),
       (2 * 2^(source d κ n + t) + 1) * width d κ n) := by
  simp only [dealer, (raw_calls G H u).2, build_calls, horner_spec,
    Finset.sum_const, repair_pairs d κ n hK, smul_eq_mul]
  congr 1 <;> ring

/-- A party regenerates each input record once and hashes that word at
the received field point. The associated public trees are retained. -/
def scan (d n : ℕ) (z : K) : ℕ × ℕ :=
  (buildCalls G H d n,
   ∑ v : Input d κ n, (horner z _ (asWord G H v)).2)

omit [Fintype K] in
theorem scan_cost (d n : ℕ) (z : K) :
    scan G H d n z =
      (2^source d κ n * (2 * (n + d * κ)), 2^source d κ n * width d κ n) := by
  simp only [scan, build_calls, horner_spec, Finset.sum_const, Finset.card_univ,
    input_card, smul_eq_mul]

/-- Trace the actual path evaluation, counting one two-child call on
each visited level. Mismatched paths terminate with the specified default. -/
def path : Tree.Word κ → List Bool → Node κ → Bool × ℕ
  | ⟨[], b⟩, [], s => (H s.seed ^^ (s.ctrl && b), 0)
  | ⟨c :: cs, b⟩, i :: is, s =>
    let v := path ⟨cs,b⟩ is (follow G c s i)
    (v.1, v.2+1)
  | _, _, _ => (false, 0)

theorem path_cost (w : Tree.Word κ) (x : List Bool) (s : Node κ)
    (h : w.levels.length = x.length) :
    path G H w x s = (evalPath G H w x s, x.length) := by
  induction x generalizing w s with
  | nil =>
    obtain ⟨cs,b⟩ := w
    cases cs <;> simp_all [path, evalPath]
  | cons i is ih =>
    obtain ⟨cs,b⟩ := w
    cases cs with
    | nil => simp at h
    | cons c cs =>
      rw [path, evalPath, ih _ _ (by simpa using h)]
      rfl

theorem outer_depth (u : Input d κ n) :
    (generated G H u).1.levels.length = n := by
  simp only [generated, publicWords, tree, generate_depth, bits_length]

theorem inner_depth (u : Input d κ n) (c : Tree.Word κ)
    (hc : c ∈ (generated G H u).2) :
    c.levels.length = κ := by
  suffices ∀ (r : Root κ) (tape : List (Root κ × Root κ)),
      c ∈ tailWords (tree κ G H) r tape → c.levels.length = κ
      from this _ _ hc
  intro r tape
  induction tape generalizing r with
  | nil => simp [tailWords]
  | cons p tape ih =>
    rw [tailWords, List.mem_cons]
    rintro (rfl | h)
    · simp only [tree, generate_depth, bits_length]
    · exact ih _ h

def initCalls (w : Tree.Word κ) (x : Root n) :=
  ∑ s : Root κ, (path G H w (bits x) ⟨s,true⟩).2

theorem init_calls (u : Input d κ n) (x : Root n) :
    initCalls G H (generated G H u).1 x = 2^κ * n := by
  have p (s : Root κ) := path_cost G H (generated G H u).1 (bits x) ⟨s,true⟩
    (by rw [outer_depth, bits_length])
  simp only [initCalls, p, bits_length, Finset.sum_const, Finset.card_univ,
    Root, Fintype.card_fin, smul_eq_mul]

/-- Charge κ calls per cached summand. The path depth is certified for
every inner tree by inner_depth and path_cost. -/
def localCalls (u : Input d κ n) (x : Root n) (k : Key (Root κ)) :=
  let c := generated G H u
  initCalls G H c.1 x + (cached G H c.2 (initial G H c.1 x) k).2 * κ

theorem local_bound (u : Input d κ n) (x : Root n) (k : Key (Root κ)) :
    localCalls G H u x k ≤ 2^κ * n + d * 2^(2*κ) * κ := by
  unfold localCalls
  dsimp only
  rw [init_calls]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right κ (weights_eval G H u x k).2) _

theorem deepest (u : Input d κ n) (x : Root n) (s : Root κ) :
    localCalls G H u x ⟨d,s⟩ = 2^κ * n + d * 2^(2*κ) * κ := by
  let c := generated G H u
  have h := full_sweep G H c.2 (initial G H c.1 x) s
  have e : c.2.length = d := by
    simp only [c, generated, publicWords, tailWords_length, List.length_ofFn]
  rw [e] at h
  unfold localCalls
  dsimp only
  rw [init_calls]
  exact congrArg (fun i => 2^κ * n + i * κ) h

/-- Every matching record in a full scan recovers the same public trees
on a valid tag. The true input is itself a match. -/
theorem scan_matches (u v : Input d κ n) (z : K) (hk : 0 < κ)
    (ht : CW.exponent (source d κ n) κ (width d κ n) ≤ t)
    (hK : Fintype.card K = 2 ^ t) :
    let p := common G H u z
    (horner p.1 _ (asWord G H v)).1 = p.2 ↔ generated G H v = generated G H u := by
  let w := asWord G H u
  let S := support G H d n
  have good : CW.repair S w z ∉ CW.bad K S w :=
    CW.repair_good (CW.good_exists hk
      (CW.bad_scaled (in_support G H u) (support_card G H d n) ht hK)) z
  dsimp only [common, CW.encode, CW.raw]
  rw [horner_spec]
  constructor
  · intro h
    apply words_equal G H
    by_contra ne
    exact good (CW.mem_bad.mpr ⟨_, in_support G H v, ne, h⟩)
  · intro h
    simp only [asWord, h]

omit [Fintype K] in
theorem eval_tail (u : Input d κ n) (x : Root n) (k : Key (Root κ)) (z : K) :
    (scan G H d n z).1 + localCalls G H u x k ≤
      2^source d κ n * (2 * (n + d * κ)) + (2^κ * n + d * 2^(2*κ) * κ) := by
  rw [scan_cost]
  exact Nat.add_le_add_left (local_bound G H u x k) _

omit [Fintype K] in
theorem eval_first (u : Input d κ n) (x : Root n) (s : Root κ) (z : K) :
    (scan G H d n z).1 + (path G H (generated G H u).1 (bits x) ⟨s,false⟩).2 =
      2^source d κ n * (2 * (n + d * κ)) + n := by
  rw [scan_cost, path_cost _ _ _ _ _ (by rw [outer_depth, bits_length]), bits_length]

/-- Emit just the spare blocks of the stretching chain. The final
branching expansion is omitted. -/
def blocks : (r : ℕ) → Root κ → EdgeStretch.Batch κ r × ℕ
  | 0, _ => (fun i => Fin.elim0 i, 0)
  | r+1, s =>
    let p := G s
    let a := blocks r (p false).seed
    (Fin.cons (EdgeStretch.spare p) a.1, a.2+1)

theorem blocks_cost (r : ℕ) (s : Root κ) :
    blocks G r s = ((EdgeStretch.stretch G r s).2, r) := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih => rw [blocks, ih]; rfl

/-- Long leaf masks are needed at the actual two outer endpoints.
Enumerating the shortened support requires no vector mask. -/
theorem vector_extra (ℓ : ℕ) (l r : Root κ) (terminal : Root κ → Root κ) :
    let R := EdgeStretch.rounds κ ℓ
    (blocks G R l).2 + (blocks G R r).2 = 2 * R ∧
    (∑ s : Root κ, (blocks G R (terminal s)).2) = 2^κ * R := by
  simp only [blocks_cost, Finset.sum_const, Finset.card_univ, Root,
    Fintype.card_fin, smul_eq_mul, two_mul, and_self]

/-- Enumerating the vector support with a fixed dummy outer payload
removes the factor two for that bit. -/
theorem vector_build (d n : ℕ) :
    (∑ v : Root n × (Root κ × Root κ) × (Fin d → Root κ × Root κ),
      (RootWork.raw G H (v.1, false, v.2)).2.length) =
      2^(source d κ n - 1) * (2 * (n + d * κ)) := by
  simp only [(raw_calls G H _).2, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Root, smul_eq_mul]
  rw [← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  have e : source d κ n - 1 = n + ((κ + κ) + (κ + κ) * d) := by
    unfold source
    rw [show n+1+2*(d+1)*κ = n+((κ+κ)+(κ+κ)*d)+1 by ring]
    omega
  rw [e]

end RootCost

#print axioms RootCost.horner_spec
#print axioms RootCost.build_calls
#print axioms RootCost.dealer_cost
#print axioms RootCost.scan_cost
#print axioms RootCost.scan_matches
#print axioms RootCost.path_cost
#print axioms RootCost.outer_depth
#print axioms RootCost.inner_depth
#print axioms RootCost.init_calls
#print axioms RootCost.local_bound
#print axioms RootCost.deepest
#print axioms RootCost.eval_first
#print axioms RootCost.eval_tail
#print axioms RootCost.blocks_cost
#print axioms RootCost.vector_extra
#print axioms RootCost.vector_build
