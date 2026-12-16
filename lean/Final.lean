import Compressed
import CompressedGame
import Budget
import Normalize

/-!
Concrete end-to-end theorems. There are m = d + 2 recipients.
A role is supplied by the channel. A recipient gets one seed and a pair
of field elements. The proof quantifies over all choices of generator coins.
The privacy theorem is a reduction in finite experiments, not an assumption
that a deterministic function is a secure PRG.
-/
noncomputable section
namespace Verified
open NestedDPF NestedDPF.Tree Compressed NestedHybrid CompressedGame

variable {d κ n : ℕ} {K : Type} [Field K] [Fintype K]
variable (G : Expand κ) (H : Root κ → Bool)

def specification (d n : ℕ)
    (hK : Fintype.card K = 2 ^ Budget.fieldBits d κ n) : Prop :=
  ∀ (u : Input d κ n) (z : K) (x : Root n),
    (gen G H u z).length = d + 2 ∧
    reconstruct G H d x (gen G H u z) = point u.1 u.2.1 x ∧
    ∀ k ∈ gen G H u z, (wire hK k).length = κ + 2 * Budget.fieldBits d κ n ∧
      (wire hK k).length ≤ 5 * (n + 1 + (d+2)*κ)

theorem exact_scheme (hk : 0 < κ)
    (hK : Fintype.card K = 2 ^ Budget.fieldBits d κ n) :
    specification G H d n hK := by
  intro u z x
  have a := perfect G H u hk le_rfl hK z x
  refine ⟨a.1, a.2, ?_⟩
  intro k _
  rw [wire_length hK k]
  exact ⟨rfl, Budget.key_bound d κ n hk⟩

theorem exists_scheme (d n : ℕ) (hk : 0 < κ) :
    ∃ (L : Type) (f : Field L) (l : Fintype L)
      (hL : @Fintype.card L l = 2 ^ Budget.fieldBits d κ n),
      @specification κ L f l G H d n hL := by
  obtain ⟨L, f, l, eq⟩ := Budget.field_exists _ (Budget.fieldBits_pos d κ n)
  exact ⟨L, f, l, eq, exact_scheme G H hk eq⟩

/-- A PIR answer is one bit computed locally. -/
def answer (d : ℕ) (db : Root n → Bool) (k : Local κ K) : Bool :=
  dot (finSpace (2^n)).seeds db (fun x => run G H d x k)

def retrieve (d : ℕ) (db : Root n → Bool) (ks : List (Local κ K)) : Bool :=
  ks.foldr (fun k y => Bool.xor (answer G H d db k) y) false

omit [Fintype K] in
private theorem exchange (d : ℕ) (db : Root n → Bool) (ks : List (Local κ K)) :
    retrieve G H d db ks =
      dot (finSpace (2^n)).seeds db (fun x => reconstruct G H d x ks) := by
  induction ks with
  | nil =>
    change false = dot (finSpace (2^n)).seeds db (fun _ => false)
    generalize (finSpace (2^n)).seeds = xs
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [dot_cons, ← ih]
  | cons k ks ih =>
    change Bool.xor (dot _ db (fun x => run G H d x k)) (retrieve G H d db ks) = _
    rw [ih, dot_xor]
    rfl

theorem pir_correct (hk : 0 < κ)
    (hK : Fintype.card K = 2 ^ Budget.fieldBits d κ n)
    (u : Input d κ n) (one : u.2.1 = true) (z : K) (db : Root n → Bool) :
    retrieve G H d db (gen G H u z) = db u.1 := by
  rw [exchange]
  have eq : (fun x => reconstruct G H d x (gen G H u z)) = point u.1 true := by
    funext x
    rw [(exact_scheme G H hk hK u z x).2.1, one]
  rw [eq, dot_point _ (finSpace (2^n)).distinct, if_pos ((finSpace (2^n)).complete u.1)]

theorem roles (u : Input d κ n) (z : K) :
    (gen G H u z).map (fun k => k.1.index) = List.range (d+2) := by
  simp only [gen, List.map_map, Function.comp_def, privateKeys]
  simpa only [List.length_ofFn] using keys_indices u.2.2.1.1 u.2.2.1.2 (List.ofFn u.2.2.2)

/-- Total transmitted bits for replicated one-bit records, including all replies. -/
theorem pir_bits (hk : 0 < κ)
    (hK : Fintype.card K = 2 ^ Budget.fieldBits d κ n)
    (u : Input d κ n) (z : K) (db : Root n → Bool) :
    ((gen G H u z).flatMap (wire hK)).length +
      ((gen G H u z).map (answer G H d db)).length =
        (d+2) * (κ + 2 * Budget.fieldBits d κ n + 1) := by
  have len : ∀ ks : List (Local κ K), (ks.flatMap (wire hK)).length =
      ks.length * (κ + 2 * Budget.fieldBits d κ n) := by
    intro ks
    induction ks with
    | nil => simp
    | cons k ks ih =>
      rw [List.flatMap_cons, List.length_append, wire_length, ih,
        List.length_cons, Nat.succ_mul ks.length, add_comm]
  rw [len, List.length_map, (exact_scheme G H hk hK u z u.1).1, Nat.mul_add _ _ 1,
    Nat.mul_one]

/-- Convert the privacy game's tape to precisely the input used by gen. -/
def tapeVector {S : Type} (l : List S) (eq : l.length = d) : Fin d → S :=
  fun i => l.get (i.cast eq.symm)

theorem tapeVector_eq {S : Type} (l : List S) (eq : l.length = d) :
    List.ofFn (tapeVector l eq) = l := by
  subst d
  exact List.ofFn_get l

def actualInput (d : ℕ) (tr : CompressedGame.Trial (Root n) (Root κ) K)
    (m : Root n × Bool) : Input d κ n :=
  (m.1, m.2, tr.2 0, tapeVector _ (NestedBridge.tape_length d (rest tr.2)))

omit [Field K] [Fintype K] in
theorem actualWord (d : ℕ) (tr : CompressedGame.Trial (Root n) (Root κ) K)
    (m : Root n × Bool) :
    packed (tree n G H) (tree κ G H) (packBits d n) d tr m =
      asWord G H (actualInput d tr m) := by
  simp only [packed, asWord, generated, actualInput, tapeVector_eq]

omit [Field K] [Fintype K] in
theorem covers (d : ℕ) (xs : List (CompressedGame.Trial (Root n) (Root κ) K)) :
    covered (tree n G H) (tree κ G H) (packBits d n) d (support G H d n) xs := by
  intro tr _
  rw [actualWord, actualWord]
  exact ⟨in_support G H _, in_support G H _⟩

/-- Select and serialize the same keys as in the repaired experiment. -/
private theorem select_map {A B : Type} (f : A → B) (xs : List A) (want : ℕ → Bool) :
    select want (xs.map f) = (select want xs).map f := by
  induction xs generalizing want with
  | nil => rfl
  | cons a xs ih =>
    cases h : want 0 <;> simp [select, h, ih]

theorem view_is_gen (d : ℕ) (tr : CompressedGame.Trial (Root n) (Root κ) K)
    (m : Root n × Bool) (want : ℕ → Bool) (z : K) :
    select want (gen G H (actualInput d tr m) z) =
      (visible d want tr).map (fun p => (p, CW.encode (support G H d n)
        (packed (tree n G H) (tree κ G H) (packBits d n) d tr m) z)) := by
  rw [gen, select_map, actualWord]
  simp only [common, privateKeys, actualInput, tapeVector_eq, visible]

/-- Count bound with no residual hypothesis about support or serialization.
    B is an upper bound on each indicated single-key count gap. -/
theorem privacy (hk : 0 < κ)
    (hK : Fintype.card K = 2 ^ Budget.fieldBits d κ n)
    (zero : Root κ) (h : ℕ) (ok : h ≤ d + 1)
    (want : ℕ → Bool) (missing : want h = false)
    (obs : List (Observer (Root n) (Root κ) K)) (B : ℕ) :
    let outer := tree n G H
    let inner := tree κ G H
    let space := finSpace (2^κ)
    let pack := @packBits κ d n
    let xs := runs d obs space zero
    let g := NestedBridge.generator outer inner zero
    let ts := trials d ((rawObservers pack obs).map (NestedBridge.adapt d want))
      (NestedBridge.pairs space) (zero, zero)
    let projected := ts.map (fun z => (project h want z.1, z.2))
    (central g d h projected).natAbs ≤ B →
    (∀ b j, j < min d h → (arm g d h projected b j).natAbs ≤ B) →
    (game outer inner pack d want (CW.encode (support G H d n)) xs).natAbs * 2 ^ κ ≤
      ((2*d+1) * B) * 2 ^ κ + xs.length * (2 * Fintype.card K) := by
  intro outer inner space pack xs g ts projected middle steps
  exact (compressed_bound outer inner space zero d h ok want missing obs pack
    (support G H d n) hk (support_card G H d n) le_rfl hK B
      (covers G H d xs) middle steps).2

/-- In probability units. The input B is the allowed single-key count gap
    over the same denominator. The two worlds may have different payloads. -/
theorem privacy_adv (hk : 0 < κ)
    (hK : Fintype.card K = 2 ^ Budget.fieldBits d κ n)
    (zero : Root κ) (h : ℕ) (ok : h ≤ d + 1)
    (want : ℕ → Bool) (missing : want h = false)
    (obs : List (Observer (Root n) (Root κ) K)) (B : ℕ) :
    let space := finSpace (2^κ)
    let pack := @packBits κ d n
    let xs := runs d obs space zero
    let g := NestedBridge.generator (tree n G H) (tree κ G H) zero
    let ts := trials d ((rawObservers pack obs).map (NestedBridge.adapt d want))
      (NestedBridge.pairs space) (zero, zero)
    let projected := ts.map (fun z => (project h want z.1, z.2))
    let denom := (xs.length : ℚ) * Fintype.card K
    let diff := game (tree n G H) (tree κ G H) pack d want (CW.encode (support G H d n)) xs
    0 < xs.length →
    (central g d h projected).natAbs ≤ B →
    (∀ b j, j < min d h → (arm g d h projected b j).natAbs ≤ B) →
    (diff.natAbs : ℚ) / denom ≤
      (2 * (d : ℚ) + 1) * (B / denom) + 2 / (2 : ℚ)^κ := by
  intro space pack xs g ts projected denom diff hx middle steps
  exact normalize_counts hx Fintype.card_pos
    (privacy G H hk hK zero h ok want missing obs B middle steps)

end Verified
