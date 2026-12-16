import Std

/-!
Finite hybrid reduction for the root-seed construction (Section 5).

* d counts extra layers: there are d+2 parties, numbered 0,...,d+1.
  The missing party is h. Every correction word is public.
* A challenge at level j uses the generator for j remaining extra layers.
  Thus the outer instance and all the inner instances can use different
  message formats (e.g. a tagged sum) and correction-word lengths.
* Each reduction draws zero or more prefix coins, chooses an ordered pair
  of messages, and receives exactly ONE endpoint of ONE fresh challenge.
  The continuation can retain the entire prefix but receives only the
  challenge's public word, selected root and fresh suffix tape.
* The finite experiments count accepting runs. Signed differences telescope
  even pointwise; for probabilities use independent uniform tapes in BOTH
  games and divide by their common cardinality. No assumption on the
  conditional distribution of a root given its correction words is made.

This file supplies a reduction, not a formal PRG theorem or a machine model
of PPT. The advantage hypotheses concern just the displayed reductions of
the chosen adversary. They do not quantify over unbounded distinguishers.
No Eval oracle is supplied. Nothing here bounds the cost of nested Eval.
-/

namespace NestedHybrid

variable {M S C R : Type}

structure Packet (S C : Type) where
  left : S
  right : S
  word : C

structure Generator (M S C R : Type) where
  gen : Nat → M → R → Packet S C
  /-- In the inner DPF this is the pair (seed, 1). -/
  inner : S → M
  /-- In the inner DPF this is the pair (all-zero seed, 1). -/
  dummy : M

abbrev Tape (R : Type) := Nat → R

def rest (t : Tape R) : Tape R := fun j => t (j+1)

structure View (S C : Type) where
  words : List C
  seeds : List S

def extend (c : C) (s : S) (v : View S C) : View S C :=
  ⟨c :: v.words, s :: v.seeds⟩

/-- Gen records the left root; the right root becomes the next secret
    address. Only at the last layer do both roots become party keys. -/
def full (g : Generator M S C R) : Nat → M → Tape R → View S C
  | 0, x, t =>
    let k := g.gen 0 x (t 0)
    ⟨[k.word], [k.left, k.right]⟩
  | d+1, x, t =>
    let k := g.gen (d+1) x (t 0)
    extend k.word k.left (full g d (g.inner k.right) (rest t))

theorem view_size (g : Generator M S C R) (d : Nat) (x : M) (t : Tape R) :
    (full g d x t).words.length = d+1 ∧
    (full g d x t).seeds.length = d+2 := by
  induction d generalizing x t with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
    have p := ih (g.inner (g.gen (d+1) x (t 0)).right) (rest t)
    simp [full, extend, p.1, p.2]

/-- Deleting a seat leaves the complete list of public words intact. -/
def hide (h : Nat) (v : View S C) : View S C :=
  ⟨v.words, v.seeds.eraseIdx h⟩

def select (want : Nat → Bool) : List S → List S
  | [] => []
  | s :: ss =>
    let ys := select (fun i => want (i+1)) ss
    if want 0 then s :: ys else ys

def coalition (want : Nat → Bool) (v : View S C) : View S C :=
  ⟨v.words, select want v.seeds⟩

def skip (h : Nat) (want : Nat → Bool) (i : Nat) :=
  want (if i < h then i else i+1)

private theorem select_erase (h : Nat) (want : Nat → Bool) (missing : want h = false)
    (ss : List S) :
    select (skip h want) (ss.eraseIdx h) = select want ss := by
  induction h generalizing want ss with
  | zero =>
    cases ss with
    | nil => rfl
    | cons x xs =>
      have z : skip 0 want = (fun i => want (i+1)) := by
        funext i
        simp [skip]
      simp [select, z, missing]
  | succ h ih =>
    cases ss with
    | nil => rfl
    | cons x xs =>
      have p := ih (fun i => want (i+1)) missing xs
      have eq : (fun i => skip (h+1) want (i+1)) =
          skip h (fun i => want (i+1)) := by
        funext i
        simp only [skip, Nat.succ_lt_succ_iff]
        split <;> rfl
      simp only [List.eraseIdx_cons_succ, select, eq, p]
      simp [skip]

/-- Any smaller coalition missing h is a deterministic projection. -/
theorem coalition_projection (h : Nat) (want : Nat → Bool) (missing : want h = false)
    (v : View S C) :
    coalition (skip h want) (hide h v) = coalition want v := by
  simp only [coalition, hide, select_erase h want missing]

/-- The adversary may choose the challenge pair and test jointly from
    its random tape. The test sees the joint view, not separate marginals. -/
structure Attack (M S C : Type) where
  x : M
  y : M
  test : View S C → Bool

inductive Side where
  | left
  | right

/-- Explicit syntax of a one-key attack. Each draw uses fresh coins.
    The continuation of ask has no access to the other root. -/
inductive Reduction (M S C R : Type) where
  | ask (level : Nat) (role : Side) (x y : M)
      (test : S → C → Tape R → Bool)
  | draw (next : R → Reduction M S C R)

def run (g : Generator M S C R) :
    Reduction M S C R → Bool → Tape R → Bool
  | .ask level role x y f, b, t =>
    let k := g.gen level (if b then y else x) (t 0)
    let s := match role with
      | .left => k.left
      | .right => k.right
    f s k.word (rest t)
  | .draw f, b, t => run g (f (t 0)) b (rest t)

def bit (b : Bool) : Int := if b then 1 else 0

def gap (g : Generator M S C R) (a : Reduction M S C R) (t : Tape R) : Int :=
  bit (run g a false t) - bit (run g a true t)

/-- Replace every link down to the missing seat by a dummy address.
    When the first seat is missing the entire suffix is generated honestly. -/
def clean (g : Generator M S C R) : Nat → Nat → M → Tape R → View S C
  | 0, h, x, t => hide h (full g 0 x t)
  | d+1, 0, x, t => hide 0 (full g (d+1) x t)
  | d+1, h+1, x, t =>
    let k := g.gen (d+1) x (t 0)
    extend k.word k.left (clean g d h g.dummy (rest t))

/-- If the left seat is missing, the right key suffices to generate all
    descendants. Otherwise the clean suffix needs no secret right root. -/
def front (g : Generator M S C R) :
    Nat → Nat → M → M → (View S C → Bool) → Reduction M S C R
  | 0, 0, x, y, f => .ask 0 .right x y (fun s c _ => f ⟨[c], [s]⟩)
  | 0, _+1, x, y, f => .ask 0 .left x y (fun s c _ => f ⟨[c], [s]⟩)
  | d+1, 0, x, y, f =>
    .ask (d+1) .right x y (fun s c t =>
      let v := full g d (g.inner s) t
      f ⟨c :: v.words, v.seeds⟩)
  | d+1, h+1, x, y, f =>
    .ask (d+1) .left x y (fun s c t =>
      f (extend c s (clean g d h g.dummy t)))

theorem front_gap (g : Generator M S C R) (d h : Nat) (ok : h ≤ d+1)
    (x y : M) (f : View S C → Bool) (t : Tape R) :
    gap g (front g d h x y f) t =
      bit (f (clean g d h x t)) - bit (f (clean g d h y t)) := by
  cases d with
  | zero =>
    cases h with
    | zero => rfl
    | succ h =>
      have hz : h = 0 := by omega
      subst h
      rfl
  | succ d => cases h <;> rfl

/-- Hop j samples the first j+1 layers itself. In particular the actual
    secret right root, the public word and the left root can be correlated.
    The challenge switches the child address, keeping the outer state. -/
def unlink (g : Generator M S C R) :
    Nat → Nat → Nat → M → (View S C → Bool) → Reduction M S C R
  | d+1, h+1, 0, x, f =>
    .draw (fun r =>
      let k := g.gen (d+1) x r
      front g d h (g.inner k.right) g.dummy (fun v => f (extend k.word k.left v)))
  | d+1, h+1, j+1, x, f =>
    .draw (fun r =>
      let k := g.gen (d+1) x r
      unlink g d h j (g.inner k.right) (fun v => f (extend k.word k.left v)))
  | d, h, _, x, f => front g d h x x f  -- unused outside j < min d h

/-- The challenge depth and role are fixed before drawing the coins.
    In particular they do not disclose the prefix or depend on the chosen
    messages, although the second-level challenge messages depend on it. -/
def requests : Nat → Nat → Side → Reduction M S C R → Prop
  | 0, level, role, .ask l s _ _ _ => l = level ∧ s = role
  | i+1, level, role, .draw f => ∀ r, requests i level role (f r)
  | _, _, _, _ => False

def needed (h : Nat) : Side :=
  if h = 0 then .right else .left

theorem front_request (g : Generator M S C R) (d h : Nat)
    (x y : M) (f : View S C → Bool) :
    requests 0 d (needed h) (front g d h x y f) := by
  cases d <;> cases h <;> exact ⟨rfl, rfl⟩

theorem unlink_request (g : Generator M S C R) (d h j : Nat)
    (valid : j < min d h) (x : M) (f : View S C → Bool) :
    requests (j+1) (d-(j+1)) (needed (h-(j+1))) (unlink g d h j x f) := by
  induction j generalizing d h x f with
  | zero =>
    cases d <;> cases h <;> try (simp at valid; done)
    simp only [unlink, requests, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    intro r
    exact front_request _ _ _ _ _ _
  | succ j ih =>
    cases d <;> cases h <;> try (simp at valid; done)
    simp only [unlink, requests, Nat.succ_sub_succ_eq_sub]
    intro r
    apply ih
    omega

def series : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + series n (fun i => f (i+1))

/-- One real world versus its clean world. Each link costs one challenge,
    rather than a second recursive call on a dummy world. -/
theorem unlink_identity (g : Generator M S C R) (d h : Nat) (ok : h ≤ d+1)
    (x : M) (f : View S C → Bool) (t : Tape R) :
    bit (f (hide h (full g d x t))) - bit (f (clean g d h x t)) =
      series (min d h) (fun j => gap g (unlink g d h j x f) t) := by
  induction d generalizing h x f t with
  | zero => simp [clean, series]
  | succ d ih =>
    cases h with
    | zero => simp [clean, series]
    | succ h =>
      let k := g.gen (d+1) x (t 0)
      let u := g.inner k.right
      let p := fun v => f (extend k.word k.left v)
      have good : h ≤ d+1 := by omega
      have one := front_gap g d h good u g.dummy p (rest t)
      have remaining := ih h good u p (rest t)
      have hm : min (d+1) (h+1) = min d h + 1 := by omega
      rw [hm, series]
      change bit (p (hide h (full g d u (rest t)))) -
          bit (p (clean g d h g.dummy (rest t))) =
          gap g (front g d h u g.dummy p) (rest t) +
          series (min d h) (fun j => gap g (unlink g d h j u p) (rest t))
      rw [one, ← remaining]
      omega

/-- A finite tape has a fixed unused suffix. The listed choices are made
    independently, and repeated elements of the coin list keep multiplicity. -/
def tapes (coins : List R) (pad : R) : Nat → List (Tape R)
  | 0 => [fun _ => pad]
  | n+1 => coins.flatMap (fun r => (tapes coins pad n).map
      (fun t => fun i => match i with | 0 => r | j+1 => t j))

abbrev Trial (M S C R : Type) := Attack M S C × Tape R

/-- Each client/attacker random tape determines one attack. These choices
    are independent of all d+1 fresh generator coin blocks. -/
def trials (d : Nat) (attacks : List (Attack M S C)) (coins : List R) (pad : R) :
    List (Trial M S C R) :=
  attacks.flatMap (fun a => (tapes coins pad (d+1)).map (fun t => (a, t)))

private theorem length_product {X Y Z : Type} (xs : List X) (ys : List Y)
    (f : X → Y → Z) :
    (xs.flatMap (fun x => ys.map (f x))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih,
        List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem tapes_length (coins : List R) (pad : R) (n : Nat) :
    (tapes coins pad n).length = coins.length ^ n := by
  induction n with
  | zero => simp [tapes]
  | succ n ih =>
    rw [tapes, length_product, ih, Nat.pow_succ, Nat.mul_comm]

theorem trials_length (d : Nat) (attacks : List (Attack M S C)) (coins : List R)
    (pad : R) :
    (trials d attacks coins pad).length = attacks.length * coins.length ^ (d+1) := by
  rw [trials, length_product, tapes_length]

def total {X : Type} : List X → (X → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + total xs f

private theorem total_add {X : Type} (xs : List X) (f g : X → Int) :
    total xs (fun a => f a + g a) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, ih]
    omega

private theorem total_sub {X : Type} (xs : List X) (f g : X → Int) :
    total xs (fun a => f a - g a) = total xs f - total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, ih]
    omega

private theorem total_series {X : Type} (xs : List X) (n : Nat) (f : X → Nat → Int) :
    total xs (fun a => series n (f a)) =
      series n (fun i => total xs (fun a => f a i)) := by
  induction n generalizing f with
  | zero =>
    simp only [series]
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [total, ih, Int.add_zero]
  | succ n ih =>
    simp only [series]
    rw [total_add, ih (fun a j => f a (j+1))]

/-- Difference between the two acceptance counts for the actual coalition. -/
def joint (g : Generator M S C R) (d h : Nat) (ts : List (Trial M S C R)) : Int :=
  total ts (fun z =>
    bit (z.1.test (hide h (full g d z.1.x z.2))) -
    bit (z.1.test (hide h (full g d z.1.y z.2))))

def central (g : Generator M S C R) (d h : Nat) (ts : List (Trial M S C R)) : Int :=
  total ts (fun z => gap g (front g d h z.1.x z.1.y z.1.test) z.2)

def arm (g : Generator M S C R) (d h : Nat) (ts : List (Trial M S C R))
    (b : Bool) (j : Nat) : Int :=
  total ts (fun z =>
    gap g (unlink g d h j (if b then z.1.y else z.1.x) z.1.test) z.2)

/-- Exact signed reduction, before any triangle inequality. For interpreting
    the RHS as fresh single-key challenges, instantiate ts using trials. -/
theorem hybrid_identity (g : Generator M S C R) (d h : Nat) (ok : h ≤ d+1)
    (ts : List (Trial M S C R)) :
    joint g d h ts = central g d h ts +
      series (min d h) (arm g d h ts false) -
      series (min d h) (arm g d h ts true) := by
  let center := fun z : Trial M S C R => gap g (front g d h z.1.x z.1.y z.1.test) z.2
  let left := fun (z : Trial M S C R) j =>
    gap g (unlink g d h j z.1.x z.1.test) z.2
  let right := fun (z : Trial M S C R) j =>
    gap g (unlink g d h j z.1.y z.1.test) z.2
  have identity :
      (fun z : Trial M S C R =>
        bit (z.1.test (hide h (full g d z.1.x z.2))) -
        bit (z.1.test (hide h (full g d z.1.y z.2)))) =
      (fun z => center z + series (min d h) (left z) -
        series (min d h) (right z)) := by
    funext z
    dsimp only [center, left, right]
    rw [front_gap g d h ok, ← unlink_identity g d h ok,
        ← unlink_identity g d h ok]
    omega
  unfold joint
  rw [identity, total_sub, total_add, total_series ts (min d h) left,
      total_series ts (min d h) right]
  rfl

private theorem series_bound (n B : Nat) (f : Nat → Int)
    (good : ∀ j, j < n → (f j).natAbs ≤ B) :
    (series n f).natAbs ≤ n * B := by
  induction n generalizing f with
  | zero => simp [series]
  | succ n ih =>
    have h0 := good 0 (by omega)
    have h1 := ih (fun j => f (j+1)) (fun j hj => good (j+1) (by omega))
    rw [series, Nat.succ_mul]
    omega

/-- Only the generated one-key attacks appear as hypotheses. An integer
    budget B is in acceptance-count units. For a nonempty product ts, all
    terms have denominator ts.length. Dividing through gives the identical
    factor on distinguishing advantage. It is 1 if h=0, at most 3 for
    three parties, and at most 2m-3 for m=d+2 parties. -/
theorem advantage_bound (g : Generator M S C R) (d h : Nat) (ok : h ≤ d+1)
    (ts : List (Trial M S C R)) (B : Nat)
    (middle : (central g d h ts).natAbs ≤ B)
    (steps : ∀ b j, j < min d h → (arm g d h ts b j).natAbs ≤ B) :
    (joint g d h ts).natAbs ≤ (2 * min d h + 1) * B := by
  have left := series_bound (min d h) B (arm g d h ts false) (steps false)
  have right := series_bound (min d h) B (arm g d h ts true) (steps true)
  rw [hybrid_identity g d h ok, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

/-- A strict coalition chooses any missing h. Project the attack *before*
    applying advantage_bound, so the reductions simulate its actual test. -/
def project (h : Nat) (want : Nat → Bool) (a : Attack M S C) : Attack M S C :=
  ⟨a.x, a.y, fun v => a.test (coalition (skip h want) v)⟩

theorem projected_game (g : Generator M S C R) (d h : Nat) (want : Nat → Bool)
    (missing : want h = false) (ts : List (Trial M S C R)) :
    joint g d h (ts.map (fun z => (project h want z.1, z.2))) =
    total ts (fun z =>
      bit (z.1.test (coalition want (full g d z.1.x z.2))) -
      bit (z.1.test (coalition want (full g d z.1.y z.2)))) := by
  induction ts with
  | nil => rfl
  | cons z ts ih =>
    unfold joint at *
    simp only [List.map_cons, total, ih]
    simp only [project, coalition_projection h want missing]

/-- The same bound for *any* strict subset, in the product experiment.
    The index h is a witness that the subset omits at least one party.
    Restricting an attacker changes only the observation, not its choices
    of the two messages or the distribution of generator coins. -/
theorem coalition_bound (g : Generator M S C R) (d h : Nat) (ok : h ≤ d+1)
    (want : Nat → Bool) (missing : want h = false)
    (attacks : List (Attack M S C)) (coins : List R) (pad : R) (B : Nat) :
    let ts := trials d attacks coins pad
    let projected := ts.map (fun z => (project h want z.1, z.2))
    (central g d h projected).natAbs ≤ B →
    (∀ b j, j < min d h → (arm g d h projected b j).natAbs ≤ B) →
    (total ts (fun z =>
      bit (z.1.test (coalition want (full g d z.1.x z.2))) -
      bit (z.1.test (coalition want (full g d z.1.y z.2))))).natAbs ≤ (2*d+1)*B := by
  intro ts projected middle steps
  rw [← projected_game g d h want missing ts]
  exact Nat.le_trans (advantage_bound g d h ok projected B middle steps)
    (Nat.mul_le_mul_right B (by omega))

end NestedHybrid
