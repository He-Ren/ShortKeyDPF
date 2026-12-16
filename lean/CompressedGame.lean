import Fingerprint
import Bridge

/-!
Finite games for repaired public-word fingerprints.

A trial samples an adversary tape (including its two messages) and all pairs
of roots. There is another independent uniform draw z in K. The adversary
sees the two transmitted field elements and every selected indexed key.
The raw reduction samples z itself and applies only the public hash. It
does not search the support or repair collisions.

All bounds are on acceptance *counts*. The common denominator for the
raw reductions and repaired game is the number of trials times |K|.
The packing function and its support are parameters. Decoding here recovers
the packed word. Recovering its typed components also requires a packing
inverse, and cryptographic security still requires efficient raw reductions
and the indicated two-party single-key bounds.
-/

noncomputable section

namespace CompressedGame
open NestedDPF NestedHybrid
open scoped Classical

variable {T : ℕ} {A S W C K : Type}

private theorem abs_sum (u : Finset K) (f : K → ℤ) :
    (∑ z ∈ u, f z).natAbs ≤ ∑ z ∈ u, (f z).natAbs := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert x u hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

section Hash
variable [Field K] [Fintype K]

/-- A test may retain arbitrary side information. For a fixed trial it
    observes exactly the same pair outside the bad set of the actual word. -/
theorem one_world {s : Finset (CW.Word T)} {w : CW.Word T} (hw : w ∈ s)
    {sBits κ t : ℕ} (hs : s.card ≤ 2 ^ sBits)
    (ht : CW.exponent sBits κ T ≤ t) (hK : Fintype.card K = 2 ^ t)
    (test : K × K → Bool) :
    (∑ z : K, (bit (test (CW.encode s w z)) -
               bit (test (CW.raw w z)))).natAbs * 2 ^ κ ≤ Fintype.card K := by
  apply le_trans _ (CW.bad_scaled hw hs ht hK)
  apply Nat.mul_le_mul_right
  apply le_trans (abs_sum _ _)
  have upper : ∀ z : K,
      (bit (test (CW.encode s w z)) - bit (test (CW.raw w z))).natAbs ≤
        if z ∈ CW.bad K s w then 1 else 0 := by
    intro z
    by_cases bad : z ∈ CW.bad K s w
    · rw [if_pos bad]
      cases test (CW.encode s w z) <;> cases test (CW.raw w z) <;> decide
    · simp [CW.encode, CW.repair, bad]
  apply le_trans (Finset.sum_le_sum (fun z _ => upper z))
  rw [Finset.sum_ite_mem _ _ (fun _ => (1 : ℕ))]
  simp

/-- Subtract the two challenge worlds after fixing all coins except z.
    The words may be distinct and their collision sets may differ. -/
theorem two_worlds {s : Finset (CW.Word T)} {w v : CW.Word T}
    (hw : w ∈ s) (hv : v ∈ s) {sBits κ t : ℕ} (hs : s.card ≤ 2 ^ sBits)
    (ht : CW.exponent sBits κ T ≤ t) (hK : Fintype.card K = 2 ^ t)
    (test : K × K → Bool) :
    ((∑ z : K, (bit (test (CW.encode s w z)) - bit (test (CW.encode s v z)))) -
     (∑ z : K, (bit (test (CW.raw w z)) - bit (test (CW.raw v z))))).natAbs *
      2 ^ κ ≤ 2 * Fintype.card K := by
  have a := one_world hw hs ht hK test
  have b := one_world hv hs ht hK test
  rw [Finset.sum_sub_distrib] at a b
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_sub_sub_comm]
  apply le_trans (Nat.mul_le_mul_right _ (Int.natAbs_sub_le _ _))
  rw [Nat.add_mul, two_mul]
  exact Nat.add_le_add a b

end Hash

/-- One choice of the adversary's coins. The transmitted pair is
    (possibly repaired field point, hash at that point). -/
structure Observer (A S K : Type) where
  x : A × Bool
  y : A × Bool
  test : K × K → List (Key S) → Bool

abbrev Trial (A S K : Type) := Observer A S K × Tape (NestedBridge.Coins S)

/-- Multiplicities in the finite experiment are retained, including when
    different generator coins lead to the same public words. -/
def runs (d : ℕ) (obs : List (Observer A S K)) (space : SeedSpace S) (zero : S) :
    List (Trial A S K) :=
  obs.flatMap (fun a =>
    (tapes (NestedBridge.pairs space) (zero, zero) (d+1)).map (fun t => (a, t)))

def visible (d : ℕ) (want : ℕ → Bool) (tr : Trial A S K) : List (Key S) :=
  select want (keys (tr.2 0).1 (tr.2 0).2 (NestedBridge.takeTape d (rest tr.2)))

section Packed
variable [DecidableEq A] [DecidableEq S]

def packed (outer : BinaryDPF A S W) (inner : BinaryDPF S S C)
    (pack : W × List C → CW.Word T) (d : ℕ) (tr : Trial A S K) (m : A × Bool) :
    CW.Word T :=
  pack (publicWords outer inner m.1 m.2 (tr.2 0).1 (tr.2 0).2
    (NestedBridge.takeTape d (rest tr.2)))

def covered (outer : BinaryDPF A S W) (inner : BinaryDPF S S C)
    (pack : W × List C → CW.Word T) (d : ℕ) (s : Finset (CW.Word T))
    (ts : List (Trial A S K)) : Prop :=
  ∀ tr ∈ ts, packed outer inner pack d tr tr.1.x ∈ s ∧
             packed outer inner pack d tr tr.1.y ∈ s

def difference (outer : BinaryDPF A S W) (inner : BinaryDPF S S C)
    (pack : W × List C → CW.Word T) (d : ℕ) (want : ℕ → Bool)
    (send : CW.Word T → K → K × K) (tr : Trial A S K) (z : K) : ℤ :=
  let f := fun pair => bit (tr.1.test pair (visible d want tr))
  f (send (packed outer inner pack d tr tr.1.x) z) -
  f (send (packed outer inner pack d tr tr.1.y) z)

def game [Fintype K] (outer : BinaryDPF A S W) (inner : BinaryDPF S S C)
    (pack : W × List C → CW.Word T) (d : ℕ) (want : ℕ → Bool)
    (send : CW.Word T → K → K × K) (ts : List (Trial A S K)) : ℤ :=
  total ts (fun tr => ∑ z : K, difference outer inner pack d want send tr z)

/-- Signed count distance between repaired and raw games. In normalized
    units this costs at most 2 / 2^κ, regardless of the support enumeration
    time and regardless of correlation with the observed private keys. -/
theorem repair_loss [Field K] [Fintype K] (outer : BinaryDPF A S W)
    (inner : BinaryDPF S S C) (pack : W × List C → CW.Word T)
    (d : ℕ) (want : ℕ → Bool) (s : Finset (CW.Word T)) (ts : List (Trial A S K))
    (support : covered outer inner pack d s ts)
    {sBits κ t : ℕ} (hs : s.card ≤ 2 ^ sBits) (ht : CW.exponent sBits κ T ≤ t)
    (hK : Fintype.card K = 2 ^ t) :
    (game outer inner pack d want (CW.encode s) ts -
     game outer inner pack d want CW.raw ts).natAbs * 2 ^ κ ≤
      ts.length * (2 * Fintype.card K) := by
  unfold game
  induction ts with
  | nil => simp [total]
  | cons tr ts ih =>
    have mem := support tr (by simp)
    have one := two_worlds mem.1 mem.2 hs ht hK
      (fun pair => tr.1.test pair (visible d want tr))
    have tail := ih (fun x hx => support x (List.mem_cons_of_mem _ hx))
    rw [total, total, add_sub_add_comm]
    apply le_trans (Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _))
    rw [Nat.add_mul, List.length_cons, Nat.succ_mul, Nat.add_comm (ts.length * _)]
    exact Nat.add_le_add one tail

end Packed

private theorem total_append {X : Type} (l r : List X) (f : X → ℤ) :
    total (l ++ r) f = total l f + total r f := by
  induction l with
  | nil => simp [total]
  | cons x xs ih => simp only [List.cons_append, total, ih, add_assoc]

private theorem total_flatMap {X Y : Type} (xs : List X) (g : X → List Y) (f : Y → ℤ) :
    total (xs.flatMap g) f = total xs (fun x => total (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, total_append, ih, total]

private theorem total_map {X Y : Type} (xs : List X) (g : X → Y) (f : Y → ℤ) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, total, ih, total]

private theorem total_univ [Fintype K] (f : K → ℤ) :
    total Finset.univ.toList f = ∑ z : K, f z := by
  have list_sum : ∀ xs : List K, total xs f = (xs.map f).sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [total, List.map_cons, List.sum_cons, ih]
  rw [list_sum, ← List.sum_toFinset f (Finset.nodup_toList _)]
  simp

private theorem sum_total [Fintype K] {X : Type} (xs : List X) (f : X → K → ℤ) :
    (∑ z : K, total xs (fun x => f x z)) = total xs (fun x => ∑ z : K, f x z) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, Finset.sum_add_distrib, ih]

section Raw
variable [Field K] [Fintype K]

/-- The reduction is randomized over z itself. We do not assume a separate
    security bound for every hardwired choice of the fingerprint point. -/
def rawAt (pack : W × List C → CW.Word T) (z : K) (a : Observer A S K) :
    NestedBridge.Adversary A S W C :=
  ⟨a.x, a.y, fun words ks => a.test (CW.raw (pack words) z) ks⟩

def rawObservers (pack : W × List C → CW.Word T) (obs : List (Observer A S K)) :
    List (NestedBridge.Adversary A S W C) :=
  (Finset.univ : Finset K).toList.flatMap (fun z => obs.map (rawAt pack z))

theorem raw_experiment (pack : W × List C → CW.Word T) (d : ℕ)
    (obs : List (Observer A S K)) (space : SeedSpace S) (zero : S) :
    NestedBridge.experiment d (rawObservers pack obs) space zero =
      (Finset.univ : Finset K).toList.flatMap (fun z =>
        (runs d obs space zero).map (fun tr => (rawAt pack z tr.1, tr.2))) := by
  simp only [NestedBridge.experiment, rawObservers, runs, List.flatMap_assoc,
    List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]

theorem raw_length (pack : W × List C → CW.Word T) (d : ℕ)
    (obs : List (Observer A S K)) (space : SeedSpace S) (zero : S) :
    (NestedBridge.experiment d (rawObservers pack obs) space zero).length =
      Fintype.card K * (runs d obs space zero).length := by
  rw [raw_experiment]
  suffices ∀ zs : List K, (zs.flatMap (fun z =>
      (runs d obs space zero).map (fun tr => (rawAt pack z tr.1, tr.2)))).length =
      zs.length * (runs d obs space zero).length by
    simpa only [Finset.length_toList, Finset.card_univ] using
      this (Finset.univ : Finset K).toList
  intro zs
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map,
      ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

variable [DecidableEq A] [DecidableEq S]

/-- The unrepaired hash game is exactly a single instance of the concrete
    product experiment from Bridge, with z absorbed into the adversary tape. -/
theorem raw_identity (outer : BinaryDPF A S W) (inner : BinaryDPF S S C)
    (pack : W × List C → CW.Word T) (d : ℕ) (want : ℕ → Bool)
    (obs : List (Observer A S K)) (space : SeedSpace S) (zero : S) :
    total (NestedBridge.experiment d (rawObservers pack obs) space zero) (fun p =>
      bit (NestedBridge.actual outer inner d want p.1 p.2 p.1.x) -
      bit (NestedBridge.actual outer inner d want p.1 p.2 p.1.y)) =
    game outer inner pack d want CW.raw (runs d obs space zero) := by
  rw [raw_experiment, total_flatMap, total_univ]
  simp only [total_map]
  exact sum_total (runs d obs space zero) (difference outer inner pack d want CW.raw)

/-- Complete reduction. B bounds the raw single-key acceptance-count gaps,
    including z as part of the reduction's coins. Divide the second conclusion
    by 2^κ times |K| times xs.length when the experiment is nonempty. Thus
    for m = d+2 the advantage is at most (2m-3) times the single-key budget
    in probability units, plus 2 / 2^κ. The repair algorithm itself need
    not be efficient for this comparison. -/
theorem compressed_bound (outer : BinaryDPF A S W) (inner : BinaryDPF S S C)
    (space : SeedSpace S) (zero : S) (d h : ℕ) (ok : h ≤ d+1)
    (want : ℕ → Bool) (missing : want h = false) (obs : List (Observer A S K))
    (pack : W × List C → CW.Word T) (s : Finset (CW.Word T))
    {sBits κ t : ℕ} (hk : 0 < κ) (hs : s.card ≤ 2 ^ sBits)
    (ht : CW.exponent sBits κ T ≤ t) (hK : Fintype.card K = 2 ^ t) (B : ℕ) :
    let xs := runs d obs space zero
    let g := NestedBridge.generator outer inner zero
    let ts := trials d ((rawObservers pack obs).map (NestedBridge.adapt d want))
      (NestedBridge.pairs space) (zero, zero)
    let projected := ts.map (fun z => (project h want z.1, z.2))
    covered outer inner pack d s xs →
    (central g d h projected).natAbs ≤ B →
    (∀ b j, j < min d h → (arm g d h projected b j).natAbs ≤ B) →
    (∀ w ∈ s, ∀ z : K, CW.decode s (CW.encode s w z) = some w) ∧
    (game outer inner pack d want (CW.encode s) xs).natAbs * 2 ^ κ ≤
      ((2*d+1) * B) * 2 ^ κ + xs.length * (2 * Fintype.card K) := by
  intro xs g ts projected support middle steps
  constructor
  · intro w hw z
    exact CW.decode_encode hw hk hs ht hK z
  · have raw := NestedBridge.concrete_bound outer inner space zero d h ok
      want missing (rawObservers pack obs) B middle steps
    rw [raw_identity] at raw
    have changeBound := repair_loss outer inner pack d want s xs support hs ht hK
    let newCount := game outer inner pack d want (CW.encode s) xs
    let oldCount := game outer inner pack d want CW.raw xs
    have triangle := Int.natAbs_add_le oldCount (newCount - oldCount)
    rw [add_sub_cancel] at triangle
    apply le_trans (Nat.mul_le_mul_right _ triangle)
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ raw) changeBound

end Raw

end CompressedGame
