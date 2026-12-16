import VectorTree
noncomputable section
namespace VectorSecurity
open NestedDPF NestedDPF.Tree TreePRG VectorTree
variable {κ n B : ℕ} (G : Long κ B)
def yes (v : Bool) : ℚ := if v then 1 else 0
abbrev Test (κ B : ℕ) := CW κ B → Bool

def ideal : ℕ → Test κ B → ℚ
  | 0, f => avg (fun b => yes (f ⟨[], b⟩))
  | d+1, f => avg (fun c => ideal d (fun w => f (consCW c w)))

def actual (b : Payload B) (xs : List Bool) (l : Node κ) (f : Test κ B) : ℚ :=
  avg fun r : Root κ => yes (f (gen G b xs l ⟨r, !l.ctrl⟩))

def suffix (b : Payload B) (a : Bool) (xs : List Bool) (l : Node κ) (f : Test κ B)
    (p : Correction κ × Root κ) : ℚ :=
  let u := follow (branch G) p.1 l a
  yes (f (consCW p.1 (gen G b xs u ⟨p.2, !u.ctrl⟩)))

def cost (b : Payload B) : List Bool → Node κ → Test κ B → (Sample κ B) → ℚ
  | [], l, f, e => yes (f ⟨[], terminal b (G l.seed).2 e.2⟩)
  | a :: xs, l, f, e =>
    suffix G b a xs l f (split (branch G) l a e.1) +
    avg (fun c => cost b xs (follow (branch G) c l a) (fun w => f (consCW c w)) e)

/-- Signed expectation gap between a PRG block and independent uniform bits. -/
def gap (t : (Sample κ B) → ℚ) : ℚ := avg (fun s => t (G s)) - avg t

private theorem avg_add {A : Type} [Fintype A] (f g : A → ℚ) :
    avg (fun a => f a + g a) = avg f + avg g := by
  unfold avg
  rw [Finset.sum_add_distrib, add_div]

private theorem gap_avg {A : Type} [Fintype A] (f : A → (Sample κ B) → ℚ) :
    gap G (fun e => avg (fun a => f a e)) = avg (fun a => gap G (f a)) := by
  unfold gap
  rw [avg_sub, avg_comm (fun a s => f a (G s)), avg_comm f]

private theorem one_step (b : Payload B) (a : Bool) (xs : List Bool) (l : Node κ) (f : Test κ B) :
    gap G (fun e => suffix G b a xs l f (split (branch G) l a e.1)) =
      actual G b (a::xs) l f -
        avg (fun c => actual G b xs (follow (branch G) c l a) (fun w => f (consCW c w))) := by
  unfold gap
  rw [avg_prod]
  simp only [avg_const]
  rw [avg_equiv (split (branch G) l a) (suffix G b a xs l f), avg_prod]
  simp only [actual, step, suffix]
  rfl

/-- The telescoping identity for an arbitrary known node, path, payload
    and Boolean test. The leaf case uses a final challenge using the leaf projection. -/
theorem telescope (b : Payload B) (xs : List Bool) (l : Node κ) (f : Test κ B) :
    actual G b xs l f - ideal xs.length f = gap G (cost G b xs l f) := by
  induction xs generalizing l f with
  | nil =>
    unfold actual gap
    rw [avg_prod]
    have h : avg (fun e : Payload B => yes (f ⟨[],terminal b (G l.seed).2 e⟩)) =
        avg (fun e => yes (f ⟨[],e⟩)) :=
      avg_equiv (perm b (G l.seed).2) (fun e => yes (f ⟨[],e⟩))
    simp only [gen,cost,ideal,List.length_nil,h,avg_const]
  | cons a xs ih =>
    let t := fun e : Sample κ B => suffix G b a xs l f (split (branch G) l a e.1)
    let rem := fun (c : Correction κ) => cost G b xs (follow (branch G) c l a) (fun w => f (consCW c w))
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
def totalTest (side : Bool) (a : Root n) (b : Payload B)
    (test : Root κ → Test κ B) (e : (Sample κ B)) : ℚ :=
  avg fun s => cost G b (bits a) ⟨s, side⟩ (test s) e

def accept (side : Bool) (a : Root n) (b : Payload B) (test : Root κ → Test κ B) : ℚ :=
  avg fun l => avg fun r =>
    yes (test (if side then r else l) (gen G b (bits a) ⟨l,false⟩ ⟨r,true⟩))

theorem single_key (side : Bool) (a : Root n) (b : Payload B)
    (test : Root κ → Test κ B) :
    accept G side a b test - avg (fun s => ideal n (test s)) =
      gap G (totalTest G side a b test) := by
  have oriented : accept G side a b test =
      avg (fun s => actual G b (bits a) ⟨s, side⟩ (test s)) := by
    cases side with
    | false => rfl
    | true =>
      unfold accept
      rw [avg_comm]
      simp only [actual, if_true, Bool.not_true]
      apply congrArg avg
      funext r
      apply congrArg avg
      funext l
      rw [swap]
  unfold totalTest
  rw [oriented, ← avg_sub, gap_avg]
  apply congrArg avg
  funext s
  simpa only [bits_length] using telescope G b (bits a) ⟨s, side⟩ (test s)

/-- Pick uniformly among all q branch positions and the leaf position. -/
def reduction (side : Bool) (a : Root n) (b : Payload B)
    (test : Root κ → Test κ B) (e : (Sample κ B)) : ℚ :=
  totalTest G side a b test e / ((n : ℚ)+1)

private theorem between {A : Type} [Fintype A] [Nonempty A] (f : A → ℚ) (u : ℚ)
    (h : ∀ a, 0 ≤ f a ∧ f a ≤ u) : 0 ≤ avg f ∧ avg f ≤ u :=
  ⟨(avg_const (A := A) 0).symm.le.trans (avg_mono (fun a => (h a).1)),
    (avg_mono (fun a => (h a).2)).trans (avg_const (A := A) u).le⟩

private theorem cost_bounds (b : Payload B) (xs : List Bool) (l : Node κ)
    (f : Test κ B) (e : (Sample κ B)) :
    0 ≤ cost G b xs l f e ∧ cost G b xs l f e ≤ (xs.length : ℚ) + 1 := by
  induction xs generalizing l f with
  | nil =>
    simp only [cost,List.length_nil,Nat.cast_zero,zero_add]
    unfold yes
    split <;> norm_num
  | cons a xs ih =>
    have h := between (fun c => cost G b xs (follow (branch G) c l a)
      (fun w => f (consCW c w)) e) (xs.length+1) (fun _ => ih _ _)
    have hs : 0 ≤ suffix G b a xs l f (split (branch G) l a e.1) ∧
        suffix G b a xs l f (split (branch G) l a e.1) ≤ 1 := by
      have hy : ∀ v : Bool, 0 ≤ yes v ∧ yes v ≤ 1 := by
        intro v
        cases v <;> simp [yes]
      exact hy _
    rw [cost, List.length_cons, Nat.cast_add, Nat.cast_one, show (xs.length : ℚ)+1+1=1+(xs.length+1) by ring]
    exact ⟨add_nonneg hs.1 h.1, add_le_add hs.2 h.2⟩

theorem reduction_range (side : Bool) (a : Root n) (b : Payload B)
    (test : Root κ → Test κ B) (e : (Sample κ B)) :
    0 ≤ reduction G side a b test e ∧ reduction G side a b test e ≤ 1 := by
  have h : 0 ≤ totalTest G side a b test e ∧ totalTest G side a b test e ≤ (n : ℚ)+1 := by
    apply between
    intro s
    simpa only [bits_length] using cost_bounds G b (bits a) ⟨s, side⟩ (test s) e
  unfold reduction
  refine ⟨div_nonneg h.1 (by positivity : (0:ℚ) ≤ n+1), ?_⟩
  rw [div_le_iff₀ (by positivity : (0:ℚ)<n+1),one_mul]
  exact h.2

theorem scale (side : Bool) (a : Root n) (b : Payload B) (test : Root κ → Test κ B) :
    gap G (totalTest G side a b test) = (n+1) * gap G (reduction G side a b test) := by
  have h : (n:ℚ)+1 ≠ 0 := by positivity
  have mul {A : Type} [Fintype A] (f : A → ℚ) :
        avg (fun a => f a / ((n : ℚ)+1)) = avg f / (n+1) := by
      unfold avg
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      ring
  unfold gap reduction
  rw [mul (fun s => totalTest G side a b test (G s)), mul (totalTest G side a b test),
      ← sub_div, mul_div_cancel₀ _ h]

/-- Both challenges may change the point and the payload. Only the two
    displayed, explicitly defined PRG tests require security bounds. -/
theorem single_key_bound (side : Bool) (a a' : Root n) (b b' : Payload B)
    (test : Root κ → Test κ B) (ε : ℚ)
    (h₀ : |gap G (reduction G side a b test)| ≤ ε)
    (h₁ : |gap G (reduction G side a' b' test)| ≤ ε) :
    |accept G side a b test - accept G side a' b' test| ≤ 2 * (n+1) * ε := by
  have eq : accept G side a b test - accept G side a' b' test =
      ((n : ℚ)+1) * (gap G (reduction G side a b test) -
        gap G (reduction G side a' b' test)) := by
    rw [mul_sub, ← scale, ← scale, ← single_key G, ← single_key G]
    ring
  rw [eq, abs_mul, abs_of_nonneg (by positivity : (0:ℚ) ≤ n+1)]
  have h : |gap G (reduction G side a b test) -
      gap G (reduction G side a' b' test)| ≤ ε + ε := by
    rw [abs_le] at h₀ h₁ ⊢
    constructor <;> linarith
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity : (0:ℚ) ≤ n+1))
  exact le_of_eq (by ring)

end VectorSecurity
