import Edge
/-!
Perfect privacy of the ideal edge game.  We use a permutation of the
client's randomness plus one translation of the independently sampled
pad matrix, conditional on the client's tape.  Neither the client nor
the sampling algorithm for the real scheme needs to know the missing
party.  The only edges whose inputs are changed in the hybrid are the
two directed stars centered at that party.
-/
noncomputable section
namespace Edge
open Finset TreePRG
variable {I V Q M T K R : Type}

section Cut
variable [DecidableEq I] [Fintype I]

def boundary (h : I) : Finset (I × I) :=
  (univ.erase h).image (fun i => (i,h)) ∪
  (univ.erase h).image (fun i => (h,i))

theorem boundary_iff (h : I) (e : I × I) :
    e ∈ boundary h ↔ (e.1 ≠ h ∧ e.2 = h) ∨ (e.1 = h ∧ e.2 ≠ h) := by
  rcases e with ⟨i,j⟩
  simp [boundary, Prod.mk.injEq, eq_comm, and_comm, and_assoc, and_left_comm]

theorem boundary_card (h : I) :
    (boundary h).card = 2 * (Fintype.card I - 1) := by
  have sep : Disjoint ((univ.erase h).image (fun i => (i,h)))
      ((univ.erase h).image (fun i => (h,i))) := by
    rw [disjoint_left]
    intro e h₁ h₂
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h₁
    obtain ⟨j, _, heq⟩ := mem_image.mp h₂
    exact (mem_erase.mp hi).1 (congrArg Prod.fst heq.symm)
  have fst : Function.Injective (fun i : I => (i,h)) :=
    fun _ _ heq => congrArg Prod.fst heq
  have snd : Function.Injective (fun i : I => (h,i)) :=
    fun _ _ heq => congrArg Prod.snd heq
  rw [boundary, card_union_of_disjoint sep,
    card_image_of_injective _ fst, card_image_of_injective _ snd, two_mul]
  simp

end Cut

def replace [DecidableEq I] (s : Finset (I × I)) (dummy : Q × V)
    (msg : I × I → Q × V) (e : I × I) : Q × V :=
  if e ∈ s then dummy else msg e

/-- Translate only the missing pad in each row. -/
def translate [DecidableEq I] [AddCommGroup V] (h : I) (c c' : I → V) :
    Equiv.Perm (Pads I V) :=
  Equiv.addRight (fun i j => if j = h then c' i - c i else 0)

section Splitting
variable [DecidableEq I] [Fintype I] [AddCommGroup V]

theorem split_translate (p : Pivot I) (h : I) (c c' : I → V) (m : Pads I V)
    (i j : I) (hi : i ≠ h) (hj : j ≠ h) :
    split p c' (translate h c c' m) i j = split p c m i j := by
  have expr (k : I) :
      translate h c c' m i k = m i k + if k = h then c' i - c i else 0 := rfl
  unfold split
  simp only [expr, if_neg hj, add_zero, sum_add_distrib, sum_ite_eq',
    mem_erase, mem_univ, and_true, if_pos (Ne.symm hi)]
  split
  · abel
  · rfl

def scene (C : Client I Q V M T) (D : Two Q V K R) (p : Pivot I)
    (h : I) (dummy : Q × V) (s : Finset (I × I)) (a : M)
    (t : T) (m : Pads I V) (r : Coins I R) : View I K :=
  observe h (generate D (replace s dummy (inputs p (C.qry a t) (C.payload a t) m)) r)

theorem scene_real (C : Client I Q V M T) (D : Two Q V K R) (p : Pivot I)
    (h : I) (dummy : Q × V) (a : M) (t : T) (m : Pads I V) (r : Coins I R) :
    scene C D p h dummy ∅ a t m r =
      observe h (generate D (inputs p (C.qry a t) (C.payload a t) m) r) := by
  have rep (msg : I × I → Q × V) : replace ∅ dummy msg = msg := by
    funext e
    simp [replace]
  simp only [scene, rep]

theorem scene_coupled (C : Client I Q V M T) (D : Two Q V K R) (p : Pivot I)
    (h : I) (dummy : Q × V) (a b : M) (t t' : T) (m : Pads I V) (r : Coins I R)
    (same : ∀ i, i ≠ h → C.qry a t i = C.qry b t' i) :
    scene C D p h dummy (boundary h) a t m r =
    scene C D p h dummy (boundary h) b t'
      (translate h (C.payload a t) (C.payload b t') m) r := by
  funext e
  obtain ⟨i,j⟩ := e
  by_cases diag : i = j
  · simp [scene, observe, project, diag]
  by_cases edge : (i,j) ∈ boundary h
  · simp [scene, observe, generate, replace, edge]
  have hi : i ≠ h := by
    intro eq
    exact edge ((boundary_iff h _).mpr (Or.inr ⟨eq, by simpa [← eq] using Ne.symm diag⟩))
  have hj : j ≠ h := by
    intro eq
    exact edge ((boundary_iff h _).mpr (Or.inl ⟨hi,eq⟩))
  simp only [scene, observe, generate, replace, if_neg edge, inputs,
    same i hi, split_translate p h _ _ _ i j hi hj]

variable [Fintype T] [Fintype V] [Fintype R]

/-- Acceptance probability with finite, independent tapes.  The adversary
can absorb any independent private coins via a rational-valued test. -/
def game (C : Client I Q V M T) (D : Two Q V K R) (p : Pivot I)
    (h : I) (dummy : Q × V) (A : View I K → ℚ) (a : M)
    (s : Finset (I × I)) : ℚ :=
  avg fun t => avg fun m => avg fun r => A (scene C D p h dummy s a t m r)

theorem ideal {C : Client I Q V M T} (D : Two Q V K R) (p : Pivot I)
    {h : I} (pr : PrivatePIR C h) (dummy : Q × V) (A : View I K → ℚ) (a b : M) :
    game C D p h dummy A a (boundary h) =
    game C D p h dummy A b (boundary h) := by
  obtain ⟨π,hπ⟩ := pr a b
  unfold game
  rw [← avg_equiv π
    (fun t => avg fun m => avg fun r => A (scene C D p h dummy (boundary h) b t m r))]
  congr 1
  funext t
  rw [← avg_equiv (translate h (C.payload a t) (C.payload b (π t)))
    (fun m => avg fun r => A (scene C D p h dummy (boundary h) b (π t) m r))]
  congr 1
  funext m
  simp_rw [scene_coupled C D p h dummy a b t (π t) m _ (hπ t)]

end Splitting
end Edge
