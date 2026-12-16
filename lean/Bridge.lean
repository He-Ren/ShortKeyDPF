import Hybrid
import Nested

/-!
One key generator for both the hybrid proof and the reconstruction proof.

The outer message is (address, bit). An inner message is a root seed;
its payload is always true, even for the dummy address. The sum tags are
only for typing. In particular the concrete distinguisher below receives
the same untagged public words and indexed private keys as NestedDPF.eval.

d is the number of inner layers. One draw is one pair of root seeds.
The finite hybrid bound is conditional on the indicated single-key attacks;
the binary interface alone supplies correctness, not cryptographic security.
-/

namespace NestedBridge
open NestedDPF NestedHybrid

variable {A S W C : Type} [DecidableEq A] [DecidableEq S]

abbrev Msg (A S : Type) := (A × Bool) ⊕ S
abbrev Words (W C : Type) := W ⊕ C
abbrev Coins (S : Type) := S × S

/-- The real generator ignores the level number: the message tag determines
    which component is used. Neither tag is secret in the reduction. -/
def generator (outer : BinaryDPF A S W) (inner : BinaryDPF S S C) (zero : S) :
    Generator (Msg A S) S (Words W C) (Coins S) where
  gen := fun _ input roots =>
    ⟨roots.1, roots.2, match input with
      | .inl (a, b) => .inl (outer.word a b roots.1 roots.2)
      | .inr seed => .inr (inner.word seed true roots.1 roots.2)⟩
  inner := Sum.inr
  dummy := .inr zero

def takeTape (d : Nat) (t : Tape (Coins S)) : List (Coins S) :=
  match d with
  | 0 => []
  | n+1 => t 0 :: takeTape n (rest t)

omit [DecidableEq S] in
theorem tape_length (d : Nat) (t : Tape (Coins S)) : (takeTape d t).length = d := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih => simp [takeTape, ih]

def encode (cw : W × List C) (ks : List (Key S)) : View S (Words W C) :=
  ⟨.inl cw.1 :: cw.2.map Sum.inr, ks.map Key.seed⟩

omit [DecidableEq S] in
private theorem seed_next (ks : List (Key S)) :
    (ks.map nextKey).map Key.seed = ks.map Key.seed := by
  induction ks with
  | nil => rfl
  | cons k ks ih => exact congrArg (List.cons k.seed) ih

/-- The right subtree generates only inner correction words. -/
theorem inner_full (outer : BinaryDPF A S W) (inner : BinaryDPF S S C)
    (zero : S) (d : Nat) (r : S) (t : Tape (Coins S)) :
    full (generator outer inner zero) d (.inr r) t =
      ⟨(tailWords inner r (takeTape (d+1) t)).map Sum.inr,
        (tailKeys r (takeTape (d+1) t)).map Key.seed⟩ := by
  induction d generalizing r t with
  | zero => rfl
  | succ d ih =>
    change extend (.inr (inner.word r true (t 0).1 (t 0).2)) (t 0).1
        (full (generator outer inner zero) d (.inr (t 0).2) (rest t)) = _
    rw [ih]
    simp only [takeTape, tailWords, tailKeys, extend, List.map_cons, seed_next, nextKey]

/-- Equality for every address, payload and random tape, before any
    observation or averaging. The first draw supplies both outer roots. -/
theorem full_eq (outer : BinaryDPF A S W) (inner : BinaryDPF S S C)
    (zero : S) (d : Nat) (a : A) (b : Bool) (t : Tape (Coins S)) :
    full (generator outer inner zero) d (.inl (a, b)) t =
      encode (publicWords outer inner a b (t 0).1 (t 0).2 (takeTape d (rest t)))
        (keys (t 0).1 (t 0).2 (takeTape d (rest t))) := by
  cases d with
  | zero => rfl
  | succ d =>
    change extend (.inl (outer.word a b (t 0).1 (t 0).2)) (t 0).1
        (full (generator outer inner zero) d (.inr (t 0).2) (rest t)) = _
    rw [inner_full]
    simp only [encode, publicWords, keys, extend, List.map_cons, seed_next]

def innerWord : Words W C → Option C
  | .inl _ => none
  | .inr c => some c

/-- Recover the public role index of each visible root from the fixed
    channels selected by want. Values on malformed views are immaterial. -/
def decode (d : Nat) (want : Nat → Bool) (v : View S (Words W C)) :
    Option ((W × List C) × List (Key S)) :=
  match v.words with
  | .inl w :: tail =>
    let indices := select want (List.range (d+2))
    let cs := tail.filterMap innerWord
    some ((w, cs), List.zipWith Key.mk indices v.seeds)
  | _ => none

private theorem select_map {X Y : Type} (f : X → Y) (want : Nat → Bool)
    (xs : List X) :
    select want (xs.map f) = (select want xs).map f := by
  induction xs generalizing want with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, select, ih]
    cases want 0 <;> rfl

omit [DecidableEq S] in
private theorem zip_keys (ks : List (Key S)) :
    List.zipWith Key.mk (ks.map Key.index) (ks.map Key.seed) = ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => exact congrArg (List.cons k) ih

private theorem tail_decode (cs : List C) :
    (cs.map (Sum.inr : C → W ⊕ C)).filterMap innerWord = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (List.cons c) ih

omit [DecidableEq S] in
theorem decode_encode (d : Nat) (want : Nat → Bool) (cw : W × List C)
    (ks : List (Key S)) (order : ks.map Key.index = List.range (d+2)) :
    decode d want (coalition want (encode cw ks)) = some (cw, select want ks) := by
  simp only [decode, coalition, encode, tail_decode, ← order, select_map, zip_keys]

/-- Any static coalition sees exactly the corresponding sublist of the
    indexed keys and all the actual public words, without any tags. -/
theorem decode_coalition (outer : BinaryDPF A S W) (inner : BinaryDPF S S C)
    (zero : S) (d : Nat) (a : A) (b : Bool) (t : Tape (Coins S))
    (want : Nat → Bool) :
    decode d want (coalition want (full (generator outer inner zero) d (.inl (a, b)) t)) =
      some (publicWords outer inner a b (t 0).1 (t 0).2 (takeTape d (rest t)),
        select want (keys (t 0).1 (t 0).2 (takeTape d (rest t)))) := by
  rw [full_eq]
  apply decode_encode
  rw [keys_indices, tape_length]

private theorem select_all {X : Type} (xs : List X) :
    select (fun _ => true) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

/-- Evaluating the decoded full hybrid view gives the prescribed point
    function. In particular, no extra private state is required to evaluate. -/
theorem reconstruction (space : SeedSpace S) (outer : BinaryDPF A S W)
    (inner : BinaryDPF S S C) (zero : S) (d : Nat) (a : A) (b : Bool)
    (t : Tape (Coins S)) (x : A) :
    let all := fun _ : Nat => true
    let v := full (generator outer inner zero) d (.inl (a, b)) t
    (decode d all (coalition all v)).map
      (fun p => combine (eval space outer inner p.1 x ()) p.2) =
      some (point a b x) := by
  dsimp only
  rw [decode_coalition, select_all]
  exact congrArg some (correct space outer inner a b (t 0).1 (t 0).2
    (takeTape d (rest t)) x ())

/-- A concrete adversary chooses two outer inputs and observes the common
    word tuple and the actual list of visible keys. Its coins are represented
    by sampling from a list of these records, retaining multiplicity. -/
structure Adversary (A S W C : Type) where
  x : A × Bool
  y : A × Bool
  test : (W × List C) → List (Key S) → Bool

def adapt (d : Nat) (want : Nat → Bool) (a : Adversary A S W C) :
    Attack (Msg A S) S (Words W C) where
  x := .inl a.x
  y := .inl a.y
  test := fun v => match decode d want v with
    | some p => a.test p.1 p.2
    | none => false

def actual (outer : BinaryDPF A S W) (inner : BinaryDPF S S C) (d : Nat)
    (want : Nat → Bool) (a : Adversary A S W C) (t : Tape (Coins S))
    (z : A × Bool) : Bool :=
  a.test (publicWords outer inner z.1 z.2 (t 0).1 (t 0).2 (takeTape d (rest t)))
    (select want (keys (t 0).1 (t 0).2 (takeTape d (rest t))))

theorem adapt_run (outer : BinaryDPF A S W) (inner : BinaryDPF S S C)
    (zero : S) (d : Nat) (want : Nat → Bool) (a : Adversary A S W C)
    (t : Tape (Coins S)) (z : A × Bool) :
    (adapt d want a).test
      (coalition want (full (generator outer inner zero) d (.inl z) t)) =
    actual outer inner d want a t z := by
  cases z
  simp only [adapt, decode_coalition, actual]

/-- One uniformly distributed root pair if each element of the seed
    enumeration is chosen uniformly and the two choices are independent. -/
def pairs (space : SeedSpace S) : List (Coins S) :=
  space.seeds.flatMap (fun l => space.seeds.map (fun r => (l, r)))

def experiment (d : Nat) (advs : List (Adversary A S W C)) (space : SeedSpace S)
    (zero : S) : List (Adversary A S W C × Tape (Coins S)) :=
  advs.flatMap (fun a =>
    (tapes (pairs space) (zero, zero) (d+1)).map (fun t => (a, t)))

omit [DecidableEq A] [DecidableEq S] in
theorem adapt_trials (d : Nat) (want : Nat → Bool)
    (advs : List (Adversary A S W C)) (space : SeedSpace S) (zero : S) :
    trials d (advs.map (adapt d want)) (pairs space) (zero, zero) =
      (experiment d advs space zero).map (fun z => (adapt d want z.1, z.2)) := by
  simp only [trials, experiment, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def]

omit [DecidableEq S] in
theorem pairs_length (space : SeedSpace S) :
    (pairs space).length = space.seeds.length * space.seeds.length := by
  suffices ∀ ls : List S, (ls.flatMap (fun l => space.seeds.map
      (fun r => (l, r)))).length = ls.length * space.seeds.length from this _
  intro ls
  induction ls with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map,
        ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

omit [DecidableEq A] [DecidableEq S] in
theorem experiment_length (d : Nat) (advs : List (Adversary A S W C))
    (space : SeedSpace S) (zero : S) :
    (experiment d advs space zero).length =
    advs.length * (space.seeds.length * space.seeds.length) ^ (d+1) := by
  have h := trials_length d (advs.map (adapt d (fun _ => true)))
    (pairs space) (zero, zero)
  rw [adapt_trials, List.length_map, List.length_map, pairs_length] at h
  exact h

/-- An attack asks two messages of the same type, even after the attacker
    sees the simulated prefix. No cross-format secrecy is required. -/
def sameFormat (outerCase : Bool) :
    Reduction (Msg A S) S (Words W C) (Coins S) → Prop
  | .ask _ _ (.inl _) (.inl _) _ => outerCase = true
  | .ask _ _ (.inr _) (.inr _) _ => outerCase = false
  | .ask _ _ _ _ _ => False
  | .draw next => ∀ r, sameFormat outerCase (next r)

theorem central_outer (outer : BinaryDPF A S W) (inner : BinaryDPF S S C)
    (zero : S) (d h : Nat) (x y : A × Bool) (f : View S (Words W C) → Bool) :
    sameFormat true (front (generator outer inner zero) d h (.inl x) (.inl y) f) := by
  cases d <;> cases h <;> rfl

theorem arm_inner (outer : BinaryDPF A S W) (inner : BinaryDPF S S C)
    (zero : S) (d h j : Nat) (valid : j < min d h)
    (x : Msg A S) (f : View S (Words W C) → Bool) :
    sameFormat false (unlink (generator outer inner zero) d h j x f) := by
  induction j generalizing d h x f with
  | zero =>
    cases d <;> cases h <;> try (simp at valid; done)
    rename_i d h
    simp only [unlink, sameFormat]
    intro r
    cases d <;> cases h <;> rfl
  | succ j ih =>
    cases d <;> cases h <;> try (simp at valid; done)
    simp only [unlink, sameFormat]
    intro r
    apply ih
    omega

/-- The finite all-but-one reduction for the *concrete* keys and public
    words. After normalization the multiplicative factor is at most 2m-3.
    Only the indicated one-key attacks on the outer or inner DPF must be
    bounded externally. No secrecy follows from PairDPF.correct alone. -/
theorem concrete_bound (outer : BinaryDPF A S W) (inner : BinaryDPF S S C)
    (space : SeedSpace S) (zero : S) (d h : Nat) (ok : h ≤ d+1)
    (want : Nat → Bool) (missing : want h = false)
    (advs : List (Adversary A S W C)) (B : Nat) :
    let g := generator outer inner zero
    let ts := trials d (advs.map (adapt d want)) (pairs space) (zero, zero)
    let projected := ts.map (fun z => (project h want z.1, z.2))
    (central g d h projected).natAbs ≤ B →
    (∀ b j, j < min d h → (arm g d h projected b j).natAbs ≤ B) →
    (total (experiment d advs space zero) (fun z =>
        bit (actual outer inner d want z.1 z.2 z.1.x) -
        bit (actual outer inner d want z.1 z.2 z.1.y))).natAbs ≤ (2*d+1)*B := by
  intro g ts projected middle steps
  have result := coalition_bound (generator outer inner zero) d h ok want missing
    (advs.map (adapt d want)) (pairs space) (zero, zero) B middle steps
  rw [adapt_trials] at result
  generalize experiment d advs space zero = casesList at result ⊢
  suffices eq :
      total (casesList.map (fun z => (adapt d want z.1, z.2))) (fun z =>
        bit (z.1.test (coalition want (full (generator outer inner zero) d z.1.x z.2))) -
        bit (z.1.test (coalition want (full (generator outer inner zero) d z.1.y z.2)))) =
      total casesList (fun z =>
        bit (actual outer inner d want z.1 z.2 z.1.x) -
        bit (actual outer inner d want z.1 z.2 z.1.y)) by
    rw [← eq]
    exact result
  clear result
  induction casesList with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons, total, ih]
    change bit ((adapt d want z.1).test
        (coalition want (full g d (.inl z.1.x) z.2))) -
        bit ((adapt d want z.1).test
        (coalition want (full g d (.inl z.1.y) z.2))) + _ = _
    rw [adapt_run, adapt_run]

end NestedBridge
