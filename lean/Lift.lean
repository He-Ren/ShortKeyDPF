import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring

/-!
Full-threshold linear private information retrieval under server splitting.

Addresses X, outer queries Q, outer random tapes R and answer coordinates B
are explicit finite alphabets when we apply the construction. The party set
is Option I. The distinguished last party none is replaced by two new parties.
Privacy uses a bijection on the tapes for each choice of the absent party.
-/

namespace LiftPIR

open Finset
abbrev Bit := ZMod 2
abbrev Slots (I : Type) := Option I
abbrev Pair := Slots Unit

/-- A correct linear protocol together with tape permutations for coalitions. -/
structure Scheme (X I Q R B : Type) [Fintype I] [Fintype B] where
  query : X → R → Slots I → Q
  coeff : X → R → Slots I → B → Bit
  answer : Slots I → (X → Bit) → Q → B → Bit
  linear : ∀ i D E q b,
    answer i (D + E) q b = answer i D q b + answer i E q b
  correct : ∀ x r D,
    (∑ i, ∑ b, coeff x r i b * answer i D (query x r i) b) = D x
  privacy : ∀ (h : Slots I) (x y : X), ∃ π : Equiv.Perm R,
    ∀ r i, i ≠ h → query x r i = query y (π r) i

/-- Re-encode the retained queries in the new query alphabet by padding. -/
structure Pad (Q U : Type) where
  put : Q → U
  read : U → Q
  cancel : ∀ q, read (put q) = q

variable {X I Q R B U S J : Type} [Fintype I] [Fintype B] [Fintype J]

namespace Scheme
variable (P : Scheme X I Q R B) (L : Scheme Q Unit U S J) (e : Pad Q U)

/-- The old query at the removed party indexes the virtual database. -/
def nested (x : X) (r : R) := P.query x r none

/-- The same inner queries serve every column. There is one client message
per server, depending only on the target and the random tape. -/
def queries (x : X) (t : R × S) : Slots (Slots I) → U
  | none => L.query (P.nested x t.1) t.2 none
  | some none => L.query (P.nested x t.1) t.2 (some ())
  | some (some i) => e.put (P.query x t.1 (some i))

def column (D : X → Bit) (b : B) : Q → Bit := fun q => P.answer none D q b

/-- Retained servers use a single nonzero block. -/
def answers [DecidableEq J] (j₀ : J) :
    Slots (Slots I) → (X → Bit) → U → B × J → Bit
  | none, D, q, b => L.answer none (P.column D b.1) q b.2
  | some none, D, q, b => L.answer (some ()) (P.column D b.1) q b.2
  | some (some i), D, q, b =>
    if b.2 = j₀ then P.answer (some i) D (e.read q) b.1 else 0

def coefficients [DecidableEq J] (j₀ : J) (x : X) (t : R × S) :
    Slots (Slots I) → B × J → Bit
  | none, b => P.coeff x t.1 none b.1 * L.coeff (P.nested x t.1) t.2 none b.2
  | some none, b =>
    P.coeff x t.1 none b.1 * L.coeff (P.nested x t.1) t.2 (some ()) b.2
  | some (some i), b => if b.2 = j₀ then P.coeff x t.1 (some i) b.1 else 0

theorem column_add (D E : X → Bit) (b : B) :
    P.column (D + E) b = P.column D b + P.column E b := by
  funext q
  exact P.linear none D E q b

/-- Exact equality for any old query, without a distributional hypothesis. -/
theorem inner_correct (D : X → Bit) (q : Q) (s : S) (b : B) :
    (∑ j, L.coeff q s none j * L.answer none (P.column D b) (L.query q s none) j)
      + (∑ j, L.coeff q s (some ()) j *
          L.answer (some ()) (P.column D b) (L.query q s (some ())) j) =
        P.answer none D q b := by
  have h := L.correct q s (P.column D b)
  rw [Fintype.sum_option, Fintype.sum_unique (ι := Unit)] at h
  exact h

/-- If a retained server is missing, the old coupling can preserve all queries
feeding the inner client. The inner tape is unchanged. -/
theorem missing_old (h : I) (x y : X) :
    ∃ π : Equiv.Perm (R × S), ∀ r i, i ≠ some (some h) →
      P.queries L e x r i = P.queries L e y (π r) i := by
  obtain ⟨π, hπ⟩ := P.privacy (some h) x y
  refine ⟨Equiv.prodCongr π (Equiv.refl S), ?_⟩
  rintro ⟨r,s⟩ i hi
  have saved : P.nested x r = P.nested y (π r) := hπ r none (by simp)
  rcases i with _ | (_ | i)
  · exact congrArg (fun z => L.query z s none) saved
  · exact congrArg (fun z => L.query z s (some ())) saved
  · exact congrArg e.put (hπ r (some i) (by simpa using hi))

/-- If a new party is missing, first couple the retained queries and then
choose an inner permutation separately over each outer tape. -/
theorem missing_new (h : Pair) (x y : X) :
    ∃ π : Equiv.Perm (R × S), ∀ r i, i ≠ h.map (fun _ => none) →
      P.queries L e x r i = P.queries L e y (π r) i := by
  obtain ⟨π, hπ⟩ := P.privacy none x y
  choose τ hτ using fun r => L.privacy h (P.nested x r) (P.nested y (π r))
  let σ : Equiv.Perm (R × S) :=
    (Equiv.prodCongrRight τ).trans (Equiv.prodCongr π (Equiv.refl S))
  refine ⟨σ, ?_⟩
  rintro ⟨r,s⟩ i hi
  rcases i with _ | (_ | i)
  · exact hτ r s none (by intro hh; subst h; exact hi rfl)
  · exact hτ r s (some ()) (by intro hh; subst h; exact hi rfl)
  · exact congrArg e.put (hπ r (some i) (by simp))

theorem queries_private (h : Slots (Slots I)) (x y : X) :
    ∃ π : Equiv.Perm (R × S), ∀ r i, i ≠ h →
      P.queries L e x r i = P.queries L e y (π r) i := by
  rcases h with _ | (_ | h)
  · exact P.missing_new L e none x y
  · exact P.missing_new L e (some ()) x y
  · exact P.missing_old L e h x y

variable [DecidableEq J] (j₀ : J)

theorem answer_linear (i : Slots (Slots I)) (D E : X → Bit) (q : U) (b : B × J) :
    P.answers L e j₀ i (D + E) q b =
    P.answers L e j₀ i D q b + P.answers L e j₀ i E q b := by
  rcases i with _ | (_ | i)
  · simp only [answers, column_add, L.linear]
  · simp only [answers, column_add, L.linear]
  · simp only [answers]
    split
    · apply P.linear
    · simp

theorem answer_correct (x : X) (t : R × S) (D : X → Bit) :
    (∑ i, ∑ b, P.coefficients L j₀ x t i b *
      P.answers L e j₀ i D (P.queries L e x t i) b) = D x := by
  rw [← P.correct x t.1 D, Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
  rw [← add_assoc]
  congr 1
  · simp only [Fintype.sum_prod_type, coefficients, answers, queries,
      mul_assoc, ← mul_sum]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    rw [← mul_add, inner_correct]
    rfl
  · apply sum_congr rfl
    intro i _
    simp [Fintype.sum_prod_type, coefficients, answers, queries, e.cancel]

/-- The constructor bundles linearity, correctness and full-threshold privacy. -/
def splitServer : Scheme X (Slots I) U (R × S) (B × J) where
  query := P.queries L e
  answer := P.answers L e j₀
  coeff := P.coefficients L j₀
  linear := P.answer_linear L e j₀
  correct := P.answer_correct L e j₀
  privacy := P.queries_private L e

/-- Equality of all finite test sums on the exposed queries follows from coupling. -/
theorem privacy_test [Fintype R] (h : Slots I) (x y : X)
    (test : ({i : Slots I // i ≠ h} → Q) → ℕ) :
    (∑ r, test (fun i => P.query x r i.1)) =
    (∑ r, test (fun i => P.query y r i.1)) := by
  obtain ⟨π, hπ⟩ := P.privacy h x y
  apply Fintype.sum_equiv π
  intro r
  exact congrArg test (funext fun i => hπ r i.1 i.2)

end Scheme
end LiftPIR
