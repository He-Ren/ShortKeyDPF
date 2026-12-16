import Leaf
import Split
import Mathlib.Algebra.Order.Ring.Abs

/-!
Finite, exact two-party reduction for both key positions. A challenge
occupies one level of a path. Earlier corrections are freshly uniform,
and later levels are generated for real. "cost" adds these Boolean tests
over all possible levels. Picking the level uniformly divides that sum by n.
This algebra does not model running time or posit pseudorandomness.
-/
noncomputable section
namespace TreePRG
open NestedDPF NestedDPF.Tree
variable {κ n : ℕ} (G : Expand κ)

def yes (v : Bool) : ℚ := if v then 1 else 0
abbrev Test (κ : ℕ) := Tree.Word κ → Bool

def ideal : ℕ → Test κ → ℚ
  | 0, f => avg (fun b => yes (f ⟨[], b⟩))
  | d+1, f => avg (fun c => ideal d (fun w => f (push c w)))

def actual (b : Bool) (xs : List Bool) (l : Node κ) (f : Test κ) : ℚ :=
  avg fun r : Root κ => yes (f (generate G leaf b xs l ⟨r, !l.ctrl⟩))

def suffix (b a : Bool) (xs : List Bool) (l : Node κ) (f : Test κ)
    (p : Correction κ × Root κ) : ℚ :=
  let u := follow G p.1 l a
  yes (f (push p.1 (generate G leaf b xs u ⟨p.2, !u.ctrl⟩)))

def cost (b : Bool) : List Bool → Node κ → Test κ → Block κ → ℚ
  | [], _, _, _ => 0
  | a :: xs, l, f, e =>
    suffix G b a xs l f (split G l a e) +
    avg (fun c => cost b xs (follow G c l a) (fun w => f (push c w)) e)

/-- Signed expectation gap between a PRG block and independent uniform bits. -/
def gap (t : Block κ → ℚ) : ℚ := avg (fun s => t (G s)) - avg t

private theorem avg_add {A : Type} [Fintype A] (f g : A → ℚ) :
    avg (fun a => f a + g a) = avg f + avg g := by
  unfold avg
  rw [Finset.sum_add_distrib, add_div]

private theorem gap_avg {A : Type} [Fintype A] (f : A → Block κ → ℚ) :
    gap G (fun e => avg (fun a => f a e)) = avg (fun a => gap G (f a)) := by
  unfold gap
  rw [avg_sub, avg_comm (fun a s => f a (G s)), avg_comm f]

private theorem one_step (b a : Bool) (xs : List Bool) (l : Node κ) (f : Test κ) :
    gap G (fun e => suffix G b a xs l f (split G l a e)) =
      actual G b (a::xs) l f -
        avg (fun c => actual G b xs (follow G c l a) (fun w => f (push c w))) := by
  unfold gap
  rw [avg_equiv (split G l a) (suffix G b a xs l f), avg_prod]
  simp only [actual, generate_step, suffix]

/-- The telescoping identity for an arbitrary known node, path, payload
    and Boolean test. The leaf case uses exact balance of the low bit. -/
theorem telescope (hk : 0 < κ) (b : Bool) (xs : List Bool) (l : Node κ) (f : Test κ) :
    actual G b xs l f - ideal xs.length f = gap G (cost G b xs l f) := by
  induction xs generalizing l f with
  | nil =>
    change avg (fun r : Root κ => yes (f ⟨[], (b ^^ leaf l.seed) ^^ leaf r⟩)) -
      avg (fun c => yes (f ⟨[], c⟩)) = avg (fun _ : Root κ => (0 : ℚ)) -
        avg (fun _ : Block κ => (0 : ℚ))
    rw [leaf_avg hk (b ^^ leaf l.seed) (fun c => yes (f ⟨[], c⟩)), avg_const, avg_const,
      sub_self, sub_self]
  | cons a xs ih =>
    let t := fun e => suffix G b a xs l f (split G l a e)
    let rem := fun (c : Correction κ) => cost G b xs (follow G c l a) (fun w => f (push c w))
    have sum : gap G (cost G b (a :: xs) l f) =
        gap G t + gap G (fun e => avg (fun c => rem c e)) := by
      change gap G (fun e => t e + avg (fun c => rem c e)) = _
      unfold gap
      rw [avg_add, avg_add]
      ring
    rw [sum, gap_avg, List.length_cons, ideal]
    unfold t rem
    simp only [one_step, ← ih, avg_sub]
    ring

/-- Average over the exposed seed. The only PRG challenge is e. -/
def totalTest (side : Bool) (a : Root n) (b : Bool)
    (test : Root κ → Test κ) (e : Block κ) : ℚ :=
  avg fun s => cost G b (bits a) ⟨s, side⟩ (test s) e

def accept (side : Bool) (a : Root n) (b : Bool) (test : Root κ → Test κ) : ℚ :=
  avg fun l => avg fun r =>
    yes (test (if side then r else l) ((tree n G leaf).word a b l r))

theorem single_key (hk : 0 < κ) (side : Bool) (a : Root n) (b : Bool)
    (test : Root κ → Test κ) :
    accept G side a b test - avg (fun s => ideal n (test s)) =
      gap G (totalTest G side a b test) := by
  have oriented : accept G side a b test =
      avg (fun s => actual G b (bits a) ⟨s, side⟩ (test s)) := by
    cases side with
    | false => rfl
    | true =>
      unfold accept
      rw [avg_comm]
      simp only [tree, actual, if_true, Bool.not_true]
      apply congrArg avg
      funext r
      apply congrArg avg
      funext l
      rw [generate_swap]
  unfold totalTest
  rw [oriented, ← avg_sub, gap_avg]
  apply congrArg avg
  funext s
  simpa only [bits_length] using telescope G hk b (bits a) ⟨s, side⟩ (test s)

/-- Random level reduction for positive depth. For depth zero, the cost is
    identically zero so no PRG call is needed. -/
def reduction (side : Bool) (a : Root n) (b : Bool)
    (test : Root κ → Test κ) (e : Block κ) : ℚ :=
  totalTest G side a b test e / (n : ℚ)

private theorem between {A : Type} [Fintype A] [Nonempty A] (f : A → ℚ) (u : ℚ)
    (h : ∀ a, 0 ≤ f a ∧ f a ≤ u) : 0 ≤ avg f ∧ avg f ≤ u :=
  ⟨(avg_const (A := A) 0).symm.le.trans (avg_mono (fun a => (h a).1)),
    (avg_mono (fun a => (h a).2)).trans (avg_const (A := A) u).le⟩

private theorem cost_bounds (b : Bool) (xs : List Bool) (l : Node κ)
    (f : Test κ) (e : Block κ) :
    0 ≤ cost G b xs l f e ∧ cost G b xs l f e ≤ xs.length := by
  induction xs generalizing l f with
  | nil => simp [cost]
  | cons a xs ih =>
    have h := between (fun c => cost G b xs (follow G c l a)
      (fun w => f (push c w)) e) xs.length (fun _ => ih _ _)
    have hs : 0 ≤ suffix G b a xs l f (split G l a e) ∧
        suffix G b a xs l f (split G l a e) ≤ 1 := by
      have hy : ∀ v : Bool, 0 ≤ yes v ∧ yes v ≤ 1 := by
        intro v
        cases v <;> simp [yes]
      exact hy _
    rw [cost, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm (xs.length : ℚ)]
    exact ⟨add_nonneg hs.1 h.1, add_le_add hs.2 h.2⟩

theorem reduction_range (side : Bool) (a : Root n) (b : Bool)
    (test : Root κ → Test κ) (e : Block κ) :
    0 ≤ reduction G side a b test e ∧ reduction G side a b test e ≤ 1 := by
  have h : 0 ≤ totalTest G side a b test e ∧ totalTest G side a b test e ≤ n := by
    apply between
    intro s
    simpa only [bits_length] using cost_bounds G b (bits a) ⟨s, side⟩ (test s) e
  unfold reduction
  refine ⟨div_nonneg h.1 (Nat.cast_nonneg n), ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  · rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn : (0 : ℚ) < n), one_mul]
    exact h.2

theorem scale (side : Bool) (a : Root n) (b : Bool) (test : Root κ → Test κ) :
    gap G (totalTest G side a b test) = n * gap G (reduction G side a b test) := by
  by_cases hn : n = 0
  · subst n
    have h : bits a = [] := List.eq_nil_of_length_eq_zero (bits_length a)
    unfold totalTest
    simp [gap, h, cost, avg_const]
  · have h : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    have mul {A : Type} [Fintype A] (f : A → ℚ) :
        avg (fun a => f a / (n : ℚ)) = avg f / n := by
      unfold avg
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      ring
    unfold gap reduction
    rw [mul (fun s => totalTest G side a b test (G s)), mul (totalTest G side a b test),
      ← sub_div, mul_div_cancel₀ _ h]

/-- Both challenges may change the point and the payload. Only the two
    displayed, explicitly defined PRG tests require security bounds. -/
theorem single_key_bound (hk : 0 < κ) (side : Bool) (a a' : Root n) (b b' : Bool)
    (test : Root κ → Test κ) (ε : ℚ)
    (h₀ : |gap G (reduction G side a b test)| ≤ ε)
    (h₁ : |gap G (reduction G side a' b' test)| ≤ ε) :
    |accept G side a b test - accept G side a' b' test| ≤ 2 * n * ε := by
  have eq : accept G side a b test - accept G side a' b' test =
      (n : ℚ) * (gap G (reduction G side a b test) -
        gap G (reduction G side a' b' test)) := by
    rw [mul_sub, ← scale, ← scale, ← single_key G hk, ← single_key G hk]
    ring
  rw [eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  have h : |gap G (reduction G side a b test) -
      gap G (reduction G side a' b' test)| ≤ ε + ε := by
    rw [abs_le] at h₀ h₁ ⊢
    constructor <;> linarith
  apply le_trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))
  exact le_of_eq (by ring)

end TreePRG
