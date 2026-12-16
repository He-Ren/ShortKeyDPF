import Std

/-!
Root-seed recursion for distributed point functions.

The outer DPF can have any domain and any payload represented by bits.
Every inner DPF shares the point at the preceding right root with payload
true. Each party knows its index, one seed, and the common correction words.
This file proves exact reconstruction for every choice of the roots. It
makes no security or running-time claim.
-/

namespace NestedDPF

/-- A single bit of a point function. -/
def point {A : Type} [DecidableEq A] (a : A) (b : Bool) (x : A) : Bool :=
  if a = x then b else false

/-- A two-party interface with explicit roots. The correction word is common.
    Correctness of the chosen instance is a hypothesis of the reduction. -/
structure PairDPF (A S C P I : Type) [DecidableEq A] (read : P → I → Bool) where
  word : A → P → S → S → C
  left : C → S → A → I → Bool
  right : C → S → A → I → Bool
  correct : ∀ (a : A) (b : P) (l r : S) (x : A) (j : I),
    Bool.xor (left (word a b l r) l x j) (right (word a b l r) r x j)
      = point a (read b j) x

abbrev BinaryDPF (A S C : Type) [DecidableEq A] :=
  PairDPF A S C Bool Unit (fun b _ => b)

/-- An explicit complete list with no repeated seeds. -/
structure SeedSpace (S : Type) where
  seeds : List S
  distinct : seeds.Nodup
  complete : ∀ s : S, s ∈ seeds

variable {A S C W P I : Type}

def dot (seeds : List S) (weight val : S → Bool) : Bool :=
  seeds.foldr (fun t rest => Bool.xor (weight t && val t) rest) false

theorem dot_cons (s : S) (ss : List S) (w f : S → Bool) :
    dot (s :: ss) w f = Bool.xor (w s && f s) (dot ss w f) := rfl

private theorem distribute (w a b x y : Bool) :
    Bool.xor (Bool.xor (w && a) x) (Bool.xor (w && b) y) =
      Bool.xor (w && Bool.xor a b) (Bool.xor x y) := by
  cases w <;> cases a <;> cases b <;> cases x <;> cases y <;> rfl

theorem dot_xor (seeds : List S) (w f g : S → Bool) :
    Bool.xor (dot seeds w f) (dot seeds w g) =
      dot seeds w (fun s => Bool.xor (f s) (g s)) := by
  induction seeds with
  | nil => rfl
  | cons s ss ih =>
    rw [dot_cons, dot_cons, dot_cons, distribute, ih]

section Selection
variable [DecidableEq S]

/-- Exact singleton selection. Also covers lists omitting the target. -/
theorem dot_point (seeds : List S) (nd : seeds.Nodup) (w : S → Bool) (a : S) :
    dot seeds w (point a true) = if a ∈ seeds then w a else false := by
  induction seeds with
  | nil => simp [dot]
  | cons s ss ih =>
    have h := List.nodup_cons.mp nd
    rw [dot_cons, ih h.2]
    by_cases e : a = s
    · subst a
      simp [point, h.1]
    · simp [point, e]

theorem dot_select (space : SeedSpace S) (inner : BinaryDPF S S C)
    (w : S → Bool) (a l r : S) :
    Bool.xor
      (dot space.seeds w (fun t => inner.left (inner.word a true l r) l t ()))
      (dot space.seeds w (fun t => inner.right (inner.word a true l r) r t ())) =
        w a := by
  rw [dot_xor]
  have eq : (fun t => Bool.xor (inner.left (inner.word a true l r) l t ())
      (inner.right (inner.word a true l r) r t ())) = point a true := by
    funext t
    exact inner.correct a true l r t ()
  rw [eq, dot_point space.seeds space.distinct, if_pos (space.complete a)]

end Selection

/-- The concrete range includes each possible seed exactly once. -/
def finSpace (n : Nat) : SeedSpace (Fin n) where
  seeds := List.finRange n
  distinct := by
    induction n with
    | zero => rw [List.finRange_zero]; exact List.nodup_nil
    | succ n ih =>
      rw [List.finRange_succ, List.nodup_cons]
      constructor
      · intro h
        obtain ⟨a, _, e⟩ := List.mem_map.mp h
        exact Nat.succ_ne_zero a.val (congrArg Fin.val e)
      · unfold List.Nodup
        rw [List.pairwise_map]
        apply List.Pairwise.imp _ ih
        intro a b ne eq
        exact ne (Fin.ext (Nat.succ.inj (congrArg Fin.val eq)))
  complete := by
    intro s
    change s ∈ List.ofFn (fun i : Fin n => i)
    exact List.mem_ofFn.mpr ⟨s, rfl⟩

/-- Integers encoding all κ-bit strings, including the all-zero seed. -/
abbrev Root (κ : Nat) := Fin (2 ^ κ)

/-- A local key excludes the common words, passed separately to evaluation.
    The index counts from zero, and need not be sent on a fixed channel. -/
structure Key (S : Type) where
  index : Nat
  seed : S

def nextKey (k : Key S) : Key S := ⟨k.index + 1, k.seed⟩

def combine (f : Key S → Bool) (keys : List (Key S)) : Bool :=
  keys.foldr (fun k v => Bool.xor (f k) v) false

theorem combine_cons (f : Key S → Bool) (k : Key S) (ks : List (Key S)) :
    combine f (k :: ks) = Bool.xor (f k) (combine f ks) := rfl

theorem combine_next (f : Key S → Bool) (ks : List (Key S)) :
    combine f (ks.map nextKey) = combine (fun k => f (nextKey k)) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [List.map_cons, combine_cons, combine_cons, ih]

/-- The empty tape leaves the current right seed with the last party.
    Otherwise the next two roots replace it and only the new right seed
    is passed down to the remaining layers. -/
def tailKeys (r : S) : List (S × S) → List (Key S)
  | [] => [⟨0, r⟩]
  | (l', r') :: tape => ⟨0, l'⟩ :: (tailKeys r' tape).map nextKey

section Tail
variable [DecidableEq S]

def tailWords (inner : BinaryDPF S S C) (r : S) : List (S × S) → List C
  | [] => []
  | (l', r') :: tape => inner.word r true l' r' :: tailWords inner r' tape

theorem tailWords_length (inner : BinaryDPF S S C) (r : S) (tape : List (S × S)) :
    (tailWords inner r tape).length = tape.length := by
  induction tape generalizing r with
  | nil => rfl
  | cons roots tape ih =>
    obtain ⟨l', r'⟩ := roots
    simp [tailWords, ih]

/-- Advance the weight table through the right branch of one layer. -/
def propagate (space : SeedSpace S) (inner : BinaryDPF S S C)
    (c : C) (w : S → Bool) (s : S) : Bool :=
  dot space.seeds w (fun t => inner.right c s t ())

/-- Evaluation with a single private seed. No target or other party's seed
    occurs in the arguments. -/
def tailEval (space : SeedSpace S) (inner : BinaryDPF S S C) :
    List C → (S → Bool) → Key S → Bool
  | [], w, k => w k.seed
  | c :: _, w, ⟨0, l⟩ => dot space.seeds w (fun t => inner.left c l t ())
  | c :: cs, w, ⟨i + 1, s⟩ =>
    tailEval space inner cs (propagate space inner c w) ⟨i, s⟩

theorem tailEval_next (space : SeedSpace S) (inner : BinaryDPF S S C)
    (c : C) (cs : List C) (w : S → Bool) (k : Key S) :
    tailEval space inner (c :: cs) w (nextKey k) =
      tailEval space inner cs (propagate space inner c w) k := by
  cases k
  rfl

/-- Induction invariant. For *any* incoming weights, the suffix reproduces
    the weight at the right root that was replaced. -/
theorem tail_correct (space : SeedSpace S) (inner : BinaryDPF S S C)
    (r : S) (tape : List (S × S)) (w : S → Bool) :
    combine (tailEval space inner (tailWords inner r tape) w) (tailKeys r tape) =
      w r := by
  induction tape generalizing r w with
  | nil => simp [tailWords, tailKeys, combine, tailEval]
  | cons roots tape ih =>
    obtain ⟨l', r'⟩ := roots
    simp only [tailWords, tailKeys, combine_cons, combine_next, tailEval_next]
    rw [ih]
    exact dot_select space inner w r l' r'

end Tail

/-- Outer left seed followed by the recursively generated tail. -/
def keys (l r : S) (tape : List (S × S)) : List (Key S) :=
  ⟨0, l⟩ :: (tailKeys r tape).map nextKey

theorem tailKeys_length (r : S) (tape : List (S × S)) :
    (tailKeys r tape).length = tape.length + 1 := by
  induction tape generalizing r with
  | nil => rfl
  | cons roots tape ih =>
    obtain ⟨l', r'⟩ := roots
    simp [tailKeys, ih]

theorem keys_length (l r : S) (tape : List (S × S)) :
    (keys l r tape).length = tape.length + 2 := by
  simp [keys, tailKeys_length]

private theorem next_indices (ks : List (Key S)) :
    (ks.map nextKey).map Key.index = (ks.map Key.index).map Nat.succ := by
  induction ks with
  | nil => rfl
  | cons k ks ih => exact congrArg (List.cons (Nat.succ k.index)) ih

theorem tailKeys_indices (r : S) (tape : List (S × S)) :
    (tailKeys r tape).map Key.index = List.range (tape.length + 1) := by
  induction tape generalizing r with
  | nil => rfl
  | cons roots tape ih =>
    obtain ⟨l', r'⟩ := roots
    rw [tailKeys, List.map_cons, next_indices, ih, List.length_cons,
      List.range_succ_eq_map (n := tape.length + 1)]

/-- Exactly one key is produced for each role, in order. -/
theorem keys_indices (l r : S) (tape : List (S × S)) :
    (keys l r tape).map Key.index = List.range (tape.length + 2) := by
  rw [keys, List.map_cons, next_indices, tailKeys_indices,
    List.range_succ_eq_map (n := tape.length + 1)]

variable [DecidableEq A]

section General
variable [DecidableEq S] {read : P → I → Bool}

def publicWords (outer : PairDPF A S W P I read) (inner : BinaryDPF S S C)
    (a : A) (b : P) (l r : S) (tape : List (S × S)) : W × List C :=
  (outer.word a b l r, tailWords inner r tape)

def eval (space : SeedSpace S) (outer : PairDPF A S W P I read)
    (inner : BinaryDPF S S C) (cw : W × List C) (x : A) (j : I) :
    Key S → Bool
  | ⟨0, l⟩ => outer.left cw.1 l x j
  | ⟨i + 1, s⟩ =>
    tailEval space inner cw.2 (fun t => outer.right cw.1 t x j) ⟨i, s⟩

theorem eval_next (space : SeedSpace S) (outer : PairDPF A S W P I read)
    (inner : BinaryDPF S S C) (cw : W × List C) (x : A) (j : I) (k : Key S) :
    eval space outer inner cw x j (nextKey k) =
      tailEval space inner cw.2 (fun t => outer.right cw.1 t x j) k := by
  cases k
  rfl

/-- Exact reconstruction of an arbitrary payload coordinate, including zero. -/
theorem correct (space : SeedSpace S) (outer : PairDPF A S W P I read)
    (inner : BinaryDPF S S C) (a : A) (b : P) (l r : S)
    (tape : List (S × S)) (x : A) (j : I) :
    combine (eval space outer inner (publicWords outer inner a b l r tape) x j)
      (keys l r tape) = point a (read b j) x := by
  simp only [keys, combine_cons, combine_next, eval_next, publicWords]
  rw [tail_correct]
  exact outer.correct a b l r x j

/-- The statement indexed by the requested number of parties. -/
theorem correct_m (m : Nat) (hm : 2 ≤ m) (space : SeedSpace S)
    (outer : PairDPF A S W P I read) (inner : BinaryDPF S S C)
    (a : A) (b : P) (l r : S) (tape : List (S × S))
    (ht : tape.length = m - 2) (x : A) (j : I) :
    (keys l r tape).length = m ∧
    combine (eval space outer inner (publicWords outer inner a b l r tape) x j)
      (keys l r tape) = if a = x then read b j else false := by
  constructor
  · rw [keys_length, ht, Nat.sub_add_cancel hm]
  · exact correct space outer inner a b l r tape x j

end General

/-- Specialization to κ-bit roots and one output bit. Both payloads are allowed. -/
theorem correct_bits (m κ : Nat) (hm : 2 ≤ m)
    (outer : BinaryDPF A (Root κ) W)
    (inner : BinaryDPF (Root κ) (Root κ) C)
    (a : A) (b : Bool) (l r : Root κ)
    (tape : List (Root κ × Root κ)) (ht : tape.length = m - 2) (x : A) :
    (keys l r tape).length = m ∧
    combine (eval (finSpace (2 ^ κ)) outer inner
      (publicWords outer inner a b l r tape) x ()) (keys l r tape) =
        if a = x then b else false :=
  correct_m m hm (finSpace (2 ^ κ)) outer inner a b l r tape ht x ()

end NestedDPF
