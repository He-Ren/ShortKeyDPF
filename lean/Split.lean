import Tree
import Fingerprint

/-!
The expansion seen at one hidden node of the two-party tree splits into
one public correction and one new hidden root. This equivalence is exact
for every fixed known node and chosen branch. No security property of the
expansion is used in the algebraic identities below.
-/

namespace TreePRG
open NestedDPF NestedDPF.Tree

abbrev Block (κ : ℕ) := Bool → Node κ

variable {κ : ℕ}

def nodeEquiv (κ : ℕ) : (Root κ × Bool) ≃ Node κ where
  toFun p := ⟨p.1, p.2⟩
  invFun s := (s.seed, s.ctrl)
  left_inv _ := rfl
  right_inv _ := rfl

def correctionEquiv (κ : ℕ) : (Root κ × (Bool → Bool)) ≃ Correction κ where
  toFun p := ⟨p.1, p.2⟩
  invFun c := (c.delta, c.flip)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance nodeFintype : Fintype (Node κ) :=
  Fintype.ofEquiv _ (nodeEquiv κ)

noncomputable instance correctionFintype : Fintype (Correction κ) :=
  Fintype.ofEquiv _ (correctionEquiv κ)

instance nodeNonempty : Nonempty (Node κ) :=
  ⟨⟨⟨0, Nat.pow_pos (by decide)⟩, false⟩⟩

instance correctionNonempty : Nonempty (Correction κ) :=
  ⟨⟨⟨0, Nat.pow_pos (by decide)⟩, fun _ => false⟩⟩

private theorem eq_node {x y : Node κ} (hs : x.seed = y.seed)
    (hc : x.ctrl = y.ctrl) : x = y := by
  cases x
  cases y
  simp_all

private theorem eq_correction {x y : Correction κ} (hs : x.delta = y.delta)
    (hc : ∀ d, x.flip d = y.flip d) : x = y := by
  have he := funext hc
  cases x
  cases y
  simp_all

private theorem seed_comm (x y : Root κ) : seedXor x y = seedXor y x :=
  congrArg BitVec.toFin (BitVec.xor_comm (BitVec.ofFin x) (BitVec.ofFin y))

private theorem seed_cancel (x y : Root κ) : seedXor x (seedXor x y) = y := by
  have h : BitVec.ofFin x ^^^ (BitVec.ofFin x ^^^ BitVec.ofFin y) = BitVec.ofFin y := by
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  exact congrArg BitVec.toFin h

/-- The hidden parent has the complementary control. -/
def mask (known : Bool) (s δ : Root κ) : Root κ :=
  if !known then seedXor s δ else s

private theorem mask_cancel (t : Bool) (s δ : Root κ) :
    mask t (mask t s δ) δ = s := by
  cases t
  · change seedXor (seedXor s δ) δ = s
    rw [seed_comm (seedXor s δ) δ, seed_comm s δ, seed_cancel]
  · rfl

private theorem flip_cancel (x y t : Bool) :
    ((x ^^ ((x ^^ y) ^^ t)) ^^ t) = y := by
  cases x <;> cases y <;> cases t <;> rfl

/-- Compute the common word without using any hidden parent seed. -/
def challengeWord (G : Expand κ) (l : Node κ) (a : Bool) (e : Block κ) :
    Correction κ where
  delta := seedXor (G l.seed (!a)).seed (e (!a)).seed
  flip d := ((G l.seed d).ctrl ^^ (e d).ctrl) ^^ (d == a)

def separate (G : Expand κ) (l : Node κ) (a : Bool) (e : Block κ) :
    Correction κ × Root κ :=
  let c := challengeWord G l a e
  (c, mask l.ctrl (e a).seed c.delta)

/-- Recover both hidden children. On the kept branch undo the mask,
    and on the other branch undo the seed correction. -/
def restore (G : Expand κ) (l : Node κ) (a : Bool)
    (p : Correction κ × Root κ) (d : Bool) : Node κ :=
  ⟨if d = a then mask l.ctrl p.2 p.1.delta
    else seedXor (G l.seed d).seed p.1.delta,
   ((G l.seed d).ctrl ^^ p.1.flip d) ^^ (d == a)⟩

theorem restore_separate (G : Expand κ) (l : Node κ) (a : Bool) (e : Block κ) :
    restore G l a (separate G l a e) = e := by
  funext d
  apply eq_node
  · by_cases same : d = a
    · subst d
      simp only [restore, separate, if_pos, mask_cancel]
    · rw [Bool.eq_not_of_ne same]
      simp [restore, separate, challengeWord, seed_cancel]
  · exact flip_cancel (G l.seed d).ctrl (e d).ctrl (d == a)

theorem separate_restore (G : Expand κ) (l : Node κ) (a : Bool)
    (p : Correction κ × Root κ) : separate G l a (restore G l a p) = p := by
  have hw : challengeWord G l a (restore G l a p) = p.1 := by
    apply eq_correction
    · simp [challengeWord, restore, seed_cancel]
    · intro d
      exact flip_cancel (G l.seed d).ctrl (p.1.flip d) (d == a)
  unfold separate
  rw [hw]
  simp [restore, mask_cancel]

/-- A uniform challenge is equivalent to independent uniform choices of
    the correction word and the next hidden root. -/
def split (G : Expand κ) (l : Node κ) (a : Bool) : Block κ ≃ (Correction κ × Root κ) where
  toFun := separate G l a
  invFun := restore G l a
  left_inv := restore_separate G l a
  right_inv := separate_restore G l a

private theorem complementary {x y : Bool} (h : (x ^^ y) = true) : y = !x := by
  cases x <;> cases y <;> simp_all

theorem generate_step (G : Expand κ) (H : Root κ → Bool) (b a : Bool)
    (as' : List Bool) (l : Node κ) (r : Root κ) :
    generate G H b (a :: as') l ⟨r, !l.ctrl⟩ =
      let p := split G l a (G r)
      let u := follow G p.1 l a
      push p.1 (generate G H b as' u ⟨p.2, !u.ctrl⟩) := by
  have active : (l.ctrl ^^ (!l.ctrl)) = true := by cases l.ctrl <;> rfl
  let c := correction G l ⟨r, !l.ctrl⟩ a
  let u := follow G c l a
  have hidden : follow G c ⟨r, !l.ctrl⟩ a =
      ⟨(split G l a (G r)).2, !u.ctrl⟩ := by
    apply eq_node
    · rfl
    · exact complementary (keep_active G l ⟨r, !l.ctrl⟩ a active)
  change push c (generate G H b as' u (follow G c ⟨r, !l.ctrl⟩ a)) = _
  rw [hidden]
  rfl

theorem correction_swap (G : Expand κ) (l r : Node κ) (a : Bool) :
    correction G l r a = correction G r l a := by
  apply eq_correction
  · exact seed_comm _ _
  · intro d
    simp only [correction]
    rw [Bool.xor_comm (G l.seed d).ctrl (G r.seed d).ctrl]

private theorem final_swap (b x y : Bool) : ((b ^^ x) ^^ y) = ((b ^^ y) ^^ x) := by
  cases b <;> cases x <;> cases y <;> rfl

/-- The roles can be exchanged at any depth, even for arbitrary controls. -/
theorem generate_swap (G : Expand κ) (H : Root κ → Bool) (b : Bool)
    (as' : List Bool) (l r : Node κ) :
    generate G H b as' l r = generate G H b as' r l := by
  induction as' generalizing l r with
  | nil =>
    rw [generate, generate, final_swap b (H l.seed) (H r.seed)]
  | cons a as' ih =>
    rw [generate, generate, correction_swap G l r a, ih]

end TreePRG
