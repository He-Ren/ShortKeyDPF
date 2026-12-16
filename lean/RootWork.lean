import Compressed

/-!
Finite schedules for the direct implementation of root recursion.
One expansion returns both children. A table cell counts one summand of
one dot product. A collision check compares a candidate with one input
slot. These are counts of specified operations, not unit-cost bit times.
-/
noncomputable section
namespace RootWork
open NestedDPF NestedDPF.Tree Compressed
open scoped Classical

variable {κ d n : ℕ} (G : Expand κ) (H : Root κ → Bool)

section Raw

/-- The correction and both path updates reuse the same two expansions. -/
private def corr (L R : Bool → Node κ) (b : Bool) : Correction κ where
  delta := seedXor (L (!b)).seed (R (!b)).seed
  flip i := ((L i).ctrl ^^ (R i).ctrl) ^^ (i == b)

private def update (c : Correction κ) (a : Bool) (child : Node κ) (b : Bool) :
    Node κ :=
  ⟨if a then seedXor child.seed c.delta else child.seed,
   child.ctrl ^^ (a && c.flip b)⟩

/-- Record one seed per invocation of the two-child generator. -/
def traceTree (b : Bool) : List Bool → Node κ → Node κ → Word κ × List (Root κ)
  | [], l, r => (⟨[], (b ^^ H l.seed) ^^ H r.seed⟩, [])
  | i :: path, l, r =>
    let L := G l.seed
    let R := G r.seed
    let c := corr L R i
    let t := traceTree b path (update c l.ctrl (L i) i) (update c r.ctrl (R i) i)
    (push c t.1, l.seed :: r.seed :: t.2)

theorem tree_trace (b : Bool) (a : List Bool) (l r : Node κ) :
    (traceTree G H b a l r).1 = generate G H b a l r ∧
    (traceTree G H b a l r).2.length = 2*a.length := by
  induction a generalizing l r with
  | nil => exact ⟨rfl,rfl⟩
  | cons i path ih =>
    let c := correction G l r i
    obtain ⟨hu,hv⟩ := ih (follow G c l i) (follow G c r i)
    constructor
    · exact congrArg (push c) hu
    · change (traceTree G H b path (follow G c l i) (follow G c r i)).2.length + 1 + 1 =
        2 * (path.length + 1)
      rw [hv]
      omega

def traceTail (r : Root κ) :
    List (Root κ × Root κ) → List (Word κ) × List (Root κ)
  | [] => ([], [])
  | (l', r') :: us =>
    let w := traceTree G H true (bits r) ⟨l',false⟩ ⟨r',true⟩
    let t := traceTail r' us
    (w.1 :: t.1, w.2 ++ t.2)

theorem tail_trace (r : Root κ) (us : List (Root κ × Root κ)) :
    (traceTail G H r us).1 = tailWords (tree κ G H) r us ∧
    (traceTail G H r us).2.length = 2*(us.length*κ) := by
  induction us generalizing r with
  | nil => simp [traceTail, tailWords]
  | cons pair us ih =>
    obtain ⟨l',r'⟩ := pair
    obtain ⟨h1,h2⟩ := tree_trace G H true (bits r) ⟨l',false⟩ ⟨r',true⟩
    obtain ⟨h3,h4⟩ := ih r'
    simp only [traceTail, tailWords, List.length_append, List.length_cons, h1, h2, h3, h4,
      bits_length]
    exact ⟨rfl, by ring⟩

def raw (u : Input d κ n) : Public κ × List (Root κ) :=
  let w := traceTree G H u.2.1 (bits u.1) ⟨u.2.2.1.1,false⟩ ⟨u.2.2.1.2,true⟩
  let t := traceTail G H u.2.2.1.2 (List.ofFn u.2.2.2)
  ((w.1,t.1), w.2 ++ t.2)

/-- Raw means one generation of all correction words before any repair. -/
theorem raw_calls (u : Input d κ n) :
    (raw G H u).1 = generated G H u ∧
    (raw G H u).2.length = 2*(n+d*κ) := by
  obtain ⟨h1,h2⟩ := tree_trace G H u.2.1 (bits u.1) ⟨u.2.2.1.1,false⟩ ⟨u.2.2.1.2,true⟩
  obtain ⟨h3,h4⟩ := tail_trace G H u.2.2.1.2 (List.ofFn u.2.2.2)
  simp only [raw, generated, publicWords, h1, h2, h3, h4, List.length_append, bits_length,
    List.length_ofFn]
  exact ⟨rfl, by ring⟩

end Raw


section Search
variable {K : Type} [Field K] [Fintype K] {t : ℕ}

/-- The unpacking search and support construction each have this input range. -/
theorem input_slots (d n : ℕ) :
    (Finset.univ : Finset (Input d κ n)).toList.length = 2 ^ source d κ n ∧
    (support G H d n).card ≤ 2 ^ source d κ n := by
  rw [Finset.length_toList, Finset.card_univ, input_card]
  exact ⟨rfl, support_card G H d n⟩

/-- Full schedule including repeated words, also an upper bound with early exit. -/
def checks (d κ n : ℕ) (K : Type) [Fintype K] : Finset (Input d κ n × K) :=
  Finset.univ

omit [Field K] in
theorem repair_pairs (d κ n : ℕ) (hK : Fintype.card K = 2^t) :
    (checks d κ n K).card = 2^(source d κ n + t) := by
  rw [checks, Finset.card_univ, Fintype.card_prod, input_card, hK, ← pow_add]

/-- All rejected field candidates in one exhaustive pass. -/
def rejected (w : CW.Word (width d κ n)) (K : Type) [Field K] [Fintype K] : Finset K :=
  ((checks d κ n K).filter (fun p =>
    asWord G H p.1 ≠ w ∧ CW.hash (asWord G H p.1) p.2 = CW.hash w p.2)).image Prod.snd

theorem rejected_eq (w : CW.Word (width d κ n)) :
    rejected G H w K = CW.bad K (support G H d n) w := by
  ext z
  rw [rejected, Finset.mem_image, CW.mem_bad]
  constructor
  · rintro ⟨⟨u,y⟩,h,rfl⟩
    exact ⟨asWord G H u, in_support G H u, (Finset.mem_filter.mp h).2⟩
  · rintro ⟨v,hv,ne,he⟩
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨(u,z), Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne,he⟩,rfl⟩

/-- Looking up those rejections implements exactly the specified fallback rule. -/
theorem repair_eq (w : CW.Word (width d κ n)) (z : K) :
    CW.repair (support G H d n) w z =
      (if z ∈ rejected G H w K then
        (Finset.univ \ rejected G H w K).toList.headD z else z) := by
  rw [rejected_eq]
  rfl

end Search


section Tables

abbrev Weights (κ : ℕ) := Vector Bool (2^κ)

def lookup (w : Weights κ) (s : Root κ) : Bool := w[s.val]

theorem tabulate (w : Root κ → Bool) : lookup (Vector.ofFn w) = w := by
  funext s
  simp [lookup]

/-- Initialize at the outer right branch for the requested address. -/
def initial (c : Word κ) (x : Root n) : Weights κ :=
  Vector.ofFn fun s => (tree n G H).right c s x ()

/-- Each new weight is a dot product against the previous cached vector. -/
def advance (c : Word κ) (w : Weights κ) : Weights κ :=
  Vector.ofFn (propagate (finSpace (2^κ)) (tree κ G H) c (lookup w))

theorem weight_rows (c : Word κ) (w : Weights κ) :
    (advance G H c w).size = 2^κ := by
  simp

theorem row_terms (κ : ℕ) : (finSpace (2^κ)).seeds.length = 2^κ := by
  simp [finSpace]

/-- A complete sweep uses one summand per (level, new seed, old seed). -/
theorem weight_cells (u : Input d κ n) :
    Fintype.card (Fin (generated G H u).2.length × Root κ × Root κ) =
      d * 2^(2*κ) := by
  simp only [generated, publicWords, tailWords_length, List.length_ofFn, Fintype.card_prod,
    Fintype.card_fin, two_mul, pow_add, Root]

/-- Return the local answer together with the number of dot-product summands
consumed. A left exit uses a single row instead of another full matrix. -/
def cached : List (Word κ) → Weights κ → Key (Root κ) → Bool × ℕ
  | [], w, k => (lookup w k.seed, 0)
  | c :: _, w, ⟨0,l⟩ =>
    (dot (finSpace (2^κ)).seeds (lookup w) (fun t => (tree κ G H).left c l t ()),
      (finSpace (2^κ)).seeds.length)
  | c :: cs, w, ⟨i+1,s⟩ =>
    let w' := advance G H c w
    let t := cached cs w' ⟨i,s⟩
    (t.1, w'.size * (finSpace (2^κ)).seeds.length + t.2)

theorem cached_bound (cs : List (Word κ)) (w : Weights κ) (k : Key (Root κ)) :
    (cached G H cs w k).1 =
      tailEval (finSpace (2^κ)) (tree κ G H) cs (lookup w) k ∧
    (cached G H cs w k).2 ≤ cs.length * 2^(2*κ) := by
  induction cs generalizing w k with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons c cs ih =>
    obtain ⟨i,s⟩ := k
    cases i with
    | zero =>
      refine ⟨rfl, ?_⟩
      rw [cached, row_terms, List.length_cons, Nat.succ_mul]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show κ ≤ 2*κ by omega)).trans
        (Nat.le_add_left _ _)
    | succ i =>
      obtain ⟨he,hl⟩ := ih (advance G H c w) ⟨i,s⟩
      constructor
      · rw [cached, tailEval]
        simp only [advance, tabulate] at he ⊢
        exact he
      · rw [cached, weight_rows, row_terms, List.length_cons, Nat.succ_mul,
          ← pow_add, ← two_mul, Nat.add_comm]
        exact Nat.add_le_add_right hl _

/-- The deepest role takes every propagation step. -/
theorem full_sweep (cs : List (Word κ)) (w : Weights κ) (s : Root κ) :
    (cached G H cs w ⟨cs.length,s⟩).2 = cs.length * 2^(2*κ) := by
  induction cs generalizing w with
  | nil => simp [cached]
  | cons c cs ih =>
    rw [List.length_cons, cached, ih, weight_rows, row_terms, Nat.succ_mul cs.length,
      ← pow_add, ← two_mul, Nat.add_comm]

/-- All tail roles give exactly the specified evaluation from the public words.
The initial vector has 2^κ outer evaluations, separate from these summands. -/
theorem weights_eval (u : Input d κ n) (x : Root n) (k : Key (Root κ)) :
    let cw := generated G H u
    let t := cached G H cw.2 (initial G H cw.1 x) k
    t.1 = eval (finSpace (2^κ)) (tree n G H) (tree κ G H) cw x () (nextKey k) ∧
      t.2 ≤ d * 2^(2*κ) := by
  let cw := generated G H u
  have hl : cw.2.length = d := by
    simp only [cw, generated, publicWords, tailWords_length, List.length_ofFn]
  have h := cached_bound G H cw.2 (initial G H cw.1 x) k
  rw [hl] at h
  dsimp only
  rw [eval_next]
  simp only [initial, tabulate] at h ⊢
  exact h

end Tables

end RootWork
