import PIRPrivacy
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Log

/-!
Exact sizes for the literal direct-folding schedule in Appendix A.
The first server is none, and the remaining m servers are indexed by Fin m.
The query program below consists of actual PIRPrivacy.Step instructions.
The response alphabet uses a separate unordered support for each later server.
-/
namespace FoldCost
open PIRPrivacy Finset
variable {m n K : ℕ}

structure Edge (m : ℕ) where
  src : Party m
  dst : Party m
  ne : src ≠ dst

def Edge.up (e : Edge m) : Edge (m+1) :=
  ⟨e.src.map Fin.castSucc, e.dst.map Fin.castSucc, by
    have h := e.ne
    cases a : e.src <;> cases b : e.dst <;> simp [a, b] at h ⊢
    exact h⟩

/-- Increasing destination order, then increasing source order. -/
def edges : (m : ℕ) → List (Edge m)
  | 0 => []
  | k+1 =>
    (edges k).map Edge.up ++
      ⟨none, some (Fin.last k), by simp⟩ ::
      (List.finRange k).map (fun i =>
        ⟨some i.castSucc, some (Fin.last k), by simp [Fin.castSucc_ne_last]⟩)

theorem edges_length (m : ℕ) : (edges m).length = (m+1).choose 2 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [edges, List.length_append, List.length_cons, List.length_map, ih,
      List.length_finRange]
    rw [Nat.choose_succ_succ (k+1) 1, Nat.choose_one_right, Nat.add_comm]

def plan (m R : ℕ) := (edges m).flatMap fun e => List.replicate R e

private theorem constant_flat {α β : Type} (xs : List α) (f : α → List β) (k : ℕ)
    (h : ∀ a, (f a).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, ih, h,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem plan_length (m R : ℕ) : (plan m R).length = R * (m+1).choose 2 := by
  unfold plan
  rw [constant_flat _ _ R (by simp), edges_length, mul_comm]

abbrev Widths (m : ℕ) := Party m → ℕ

/-- The original word is followed by the labels in order of arrival.
The step semantics prepends to the extra list, hence reverse it here. -/
def labels (v : Local n) := List.ofFn v.1 ++ v.2.reverse

def size (v : State (Party m) n) : Widths m := fun i => (labels (v i)).length

def table (n : ℕ) (e : Edge m) (x : Widths m) : List (Step (Party m) n) :=
  (List.finRange (x e.src)).flatMap fun a =>
    (List.finRange n).map fun j =>
      ⟨e.src, e.dst, e.ne, fun v => (labels v).getD a.val false, j⟩

theorem table_length (n : ℕ) (e : Edge m) (x : Widths m) :
    (table n e x).length = x e.src * n := by
  unfold table
  rw [constant_flat _ _ n (by simp), List.length_finRange]

def grow (n : ℕ) (e : Edge m) (x : Widths m) : Widths m := fun i =>
  x i + (if i = e.src then x e.src * n else 0) +
    (if i = e.dst then x e.src * n else 0)

def widths (n : ℕ) : List (Edge m) → Widths m → Widths m
  | [], x => x
  | e :: t, x => widths n t (grow n e x)

def steps (n : ℕ) : List (Edge m) → Widths m → List (Step (Party m) n)
  | [], _ => []
  | e :: t, x => table n e x ++ steps n t (grow n e x)

/-- A single pass counts the whole frozen source, once on each endpoint. -/
theorem grow_total (n : ℕ) (e : Edge m) (x : Widths m) :
    (∑ i, grow n e x i) = (∑ i, x i) + 2 * (x e.src * n) := by
  simp [grow, Finset.sum_add_distrib, two_mul, add_assoc]

theorem grow_source (n : ℕ) (e : Edge m) (x : Widths m) :
    grow n e x e.src = x e.src * (1+n) := by
  simp [grow, e.ne, mul_add]

theorem scheduled_total (n : ℕ) (p : List (Edge m)) (x : Widths m) :
    (∑ i, widths n p x i) = (∑ i, x i) + 2 * (steps n p x).length := by
  induction p generalizing x with
  | nil => simp [widths, steps]
  | cons e p ih =>
    rw [widths, ih, grow_total, steps, List.length_append, table_length, mul_add, add_assoc]

theorem width_bound (n : ℕ) (p : List (Edge m)) (x : Widths m) :
    (∑ i, widths n p x i) ≤ (∑ i, x i) * (1+2*n)^p.length := by
  induction p generalizing x with
  | nil => simp [widths]
  | cons e p ih =>
    rw [widths, List.length_cons, pow_succ', ← mul_assoc]
    refine (ih _).trans (Nat.mul_le_mul_right _ ?_)
    have h : x e.src ≤ ∑ i, x i :=
      Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ _)
    rw [grow_total]
    calc
      _ ≤ (∑ i, x i) + 2 * ((∑ i, x i) * n) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right n h)) _
      _ = _ := by ring

/-- The number of endpoint writes made by an arbitrary program. -/
def writes (i : Party m) : List (Step (Party m) n) → ℕ
  | [] => 0
  | s :: ss => (if i = s.src then 1 else 0) + (if i = s.dst then 1 else 0) + writes i ss

theorem run_size (ss : List (Step (Party m) n)) (v : State (Party m) n)
    (r : Pads ss) (i : Party m) :
    size (run ss v r) i = size v i + writes i ss := by
  induction ss generalizing v with
  | nil => simp [run, writes]
  | cons s ss ih =>
    rw [run, ih, writes]
    by_cases hs : i = s.src
    · subst i
      simp [size, labels, advance, s.different, add_assoc]
    · by_cases hd : i = s.dst <;>
        simp [size, labels, advance, hs, hd, s.different.symm, add_assoc]

theorem writes_append (i : Party m) (p q : List (Step (Party m) n)) :
    writes i (p ++ q) = writes i p + writes i q := by
  induction p with
  | nil => simp [writes]
  | cons s ss ih => simp [writes, ih, add_assoc]

private theorem writes_same (i : Party m) (e : Edge m) (ss : List (Step (Party m) n))
    (h : ∀ s ∈ ss, s.src = e.src ∧ s.dst = e.dst) :
    writes i ss = (if i = e.src then ss.length else 0) +
      (if i = e.dst then ss.length else 0) := by
  induction ss with
  | nil => simp [writes]
  | cons s ss ih =>
    obtain ⟨a,b⟩ := h s (by simp)
    rw [writes, a, b, ih (fun t ht => h t (by simp [ht])), List.length_cons]
    split_ifs <;> omega

theorem table_writes (n : ℕ) (i : Party m) (e : Edge m) (x : Widths m) :
    x i + writes i (table n e x) = grow n e x i := by
  rw [writes_same i e, table_length, grow, add_assoc]
  intro s hs
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hs
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
  exact ⟨rfl, rfl⟩

theorem writes_steps (n : ℕ) (p : List (Edge m)) (x : Widths m) (i : Party m) :
    x i + writes i (steps n p x) = widths n p x i := by
  induction p generalizing x with
  | nil => simp [steps, widths, writes]
  | cons e t ih => rw [steps, writes_append, ← add_assoc, table_writes, ih, widths]

def program (m n R : ℕ) := steps n (plan m R) (fun _ => n)

theorem query_widths (R : ℕ) (a : Word n) (r : Tape (program m n R)) :
    size (query (program m n R) a r) = widths n (plan m R) (fun _ => n) := by
  funext i
  unfold query
  rw [run_size, ← writes_steps]
  have init : size (initial a r.1) i = n := by cases i <;> simp [size, labels, initial]
  rw [init]
  rfl

theorem upload_exact (R : ℕ) (a : Word n) (r : Tape (program m n R)) :
    (∑ i, size (query (program m n R) a r) i) = (m+1)*n + 2*(program m n R).length := by
  rw [query_widths, scheduled_total]
  simp [program, Party]

theorem upload_bound (R : ℕ) (a : Word n) (r : Tape (program m n R)) :
    (∑ i, size (query (program m n R) a r) i) ≤
      (m+1)*n*(1+2*n)^(R * (m+1).choose 2) := by
  rw [query_widths]
  have h := width_bound n (plan m R) (fun _ => n)
  rw [plan_length] at h
  simpa [Party] using h

/-- A coordinate is either absent or present exactly once in a support. -/
def small (n K : ℕ) : Finset (Finset (Fin n)) :=
  (range (min n (K-1) + 1)).biUnion (fun j => powersetCard j univ)

theorem mem_small {s : Finset (Fin n)} (hk : 0 < K) : s ∈ small n K ↔ s.card < K := by
  have bound : s.card ≤ n := by simpa using card_le_univ s
  simp only [small, mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨_, by omega, rfl⟩

theorem small_card (n K : ℕ) :
    (small n K).card = ∑ j ∈ range (min n (K-1) + 1), n.choose j := by
  unfold small
  rw [card_biUnion]
  · simp [card_powersetCard]
  intro i _ j _ hij
  refine disjoint_left.mpr ?_
  intro s hi hj
  exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

abbrev Index (m n K : ℕ) := Fin m → ↥(small n K)

theorem answer_length (m n K : ℕ) :
    Fintype.card (Index m n K) =
      (∑ j ∈ range (min n (K-1) + 1), n.choose j)^m := by
  simp [Index, Fintype.card_fun, small_card]

/-- Concatenate one list per later server, using a fixed enumeration within each block. -/
noncomputable def prefixOf (s : Fin m → Finset (Fin n)) : Support (Party m) n :=
  (List.finRange m).flatMap fun i => (s i).toList.map fun j => (some i,j)

theorem mem_prefix (s : Fin m → Finset (Fin n)) (i : Fin m) (j : Fin n) :
    (some i,j) ∈ prefixOf s ↔ j ∈ s i := by
  simp [prefixOf, List.mem_flatMap, List.mem_map]

noncomputable def slotOf (p : Party m × Index m n K) : Slot (Party m) n :=
  (p.1, prefixOf (fun i => (p.2 i).val))

theorem injective_slot : Function.Injective (@slotOf m n K) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  obtain ⟨rfl,hst⟩ := Prod.mk.inj h
  congr 1
  funext u
  apply Subtype.ext
  ext c
  have e := congrArg (fun l => (some u,c) ∈ l) hst
  simpa [mem_prefix] using Iff.of_eq e

noncomputable def slots (m n K : ℕ) : List (Slot (Party m) n) :=
  (univ.image (@slotOf m n K)).toList

theorem slots_length (m n K : ℕ) :
    (slots m n K).length = (m+1) * (∑ j ∈ range (min n (K-1) + 1), n.choose j)^m := by
  rw [slots, length_toList, card_image_of_injective _ injective_slot, card_univ,
    Fintype.card_prod, answer_length]
  simp [Party]

/-- Given a multilinear expansion whose prefix blocks are small, the exact
tuple dictionary suffices for the existing local summation and decoder. -/
theorem slots_correct (R : ℕ) (a : Word n) (r : Tape (program m n R))
    (D : Word n → Bool) (f : Expr (Party m) n)
    (rep : ∀ v, original v f = D (shareSum v))
    (ok : Projected (query (program m n R) a r) f) (hk : 0 < K)
    (low : ∀ u ∈ compile f, ∃ s : Fin m → Finset (Fin n),
      u.slot.2 = prefixOf s ∧ ∀ j, (s j).card < K) :
    decode (slots m n K) (fun i => (initial a r.1 i).1)
      (fun s => answer (compile f) s (query (program m n R) a r s.1)) = D a := by
  apply folded_PIR_correct _ _ _ _ _ rep ok _ (nodup_toList _)
  intro u hu
  obtain ⟨s,hs,smallS⟩ := low u hu
  refine mem_toList.mpr (mem_image.mpr ⟨(u.slot.1, fun i =>
    ⟨s i, (mem_small hk).mpr (smallS i)⟩), mem_univ _, ?_⟩)
  exact Prod.ext rfl hs.symm

theorem communication (R K : ℕ) (a : Word n) (r : Tape (program m n R)) :
    (∑ i, size (query (program m n R) a r) i) + (slots m n K).length ≤
      (m+1)*n*(1+2*n)^(R * (m+1).choose 2) +
      (m+1) * (∑ j ∈ range (min n (K-1) + 1), n.choose j)^m := by
  rw [slots_length]
  exact Nat.add_le_add_right (upload_bound R a r) _

theorem widths_append (n : ℕ) (p q : List (Edge m)) (x : Widths m) :
    widths n (p ++ q) x = widths n q (widths n p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons e p ih => simp only [List.cons_append, widths, ih]

private theorem expand (n R x : ℕ) :
    x + x*((1+n)^R - 1) = x*(1+n)^R := by
  have hp : 1 ≤ (1+n)^R := Nat.pow_pos (by omega)
  simpa only [Nat.mul_one] using
    (show x*1 + x*((1+n)^R - 1) = x*(1+n)^R from by
       rw [← Nat.mul_add, Nat.add_sub_of_le hp])

theorem repeat_width (n R : ℕ) (e : Edge m) (x : Widths m) (i : Party m) :
    widths n (List.replicate R e) x i =
      x i + if i = e.src ∨ i = e.dst then x e.src*((1+n)^R - 1) else 0 := by
  induction R generalizing x with
  | zero => simp [widths]
  | succ R ih =>
    rw [List.replicate_succ, widths, ih, grow_source, pow_succ']
    have inc : x e.src*n + x e.src*(1+n)*((1+n)^R - 1) =
        x e.src*((1+n)*(1+n)^R - 1) := by
      have a := expand n R (x e.src * (1+n))
      have b := expand n (R+1) (x e.src)
      rw [pow_succ', ← mul_assoc] at b
      rw [Nat.mul_add (x e.src) 1 n, Nat.mul_one] at a b
      rw [Nat.mul_add (x e.src) 1 n, Nat.mul_one]
      omega
    by_cases hi : i = e.src
    · subst i
      simp [grow, e.ne, add_assoc, inc]
    · by_cases hj : i = e.dst
      · subst i
        simp [grow, e.ne.symm, add_assoc, inc]
      · simp [grow, hi, hj]

private def e12 : Edge 2 := ⟨none, some 0, by decide⟩
private def e13 : Edge 2 := ⟨none, some 1, by decide⟩
private def e23 : Edge 2 := ⟨some 0, some 1, by decide⟩

theorem three_widths (R : ℕ) (a : Word n) (r : Tape (program 2 n R)) :
    let A := (1+n)^R
    let q := size (query (program 2 n R) a r)
    q none = n*A^2 ∧ q (some 0) = n*A^2 ∧ q (some 1) = n+2*n*A*(A-1) := by
  have h : edges 2 = [e12,e13,e23] := by rfl
  dsimp only
  rw [query_widths]
  simp only [plan, h, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    widths_append, repeat_width]
  simp [e12, e13, e23, expand, ← mul_assoc, pow_two]
  ring

#print axioms plan_length
#print axioms table_length
#print axioms grow_total
#print axioms query_widths
#print axioms upload_exact
#print axioms upload_bound
#print axioms answer_length
#print axioms slots_length
#print axioms slots_correct
#print axioms communication
#print axioms repeat_width
#print axioms three_widths

end FoldCost
