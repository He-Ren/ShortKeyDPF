import LiftBounds
import ShiftPIR

/-!
From an explicit shift polynomial to the base input of server splitting.
The query alphabet is padded to any greater bit budget.
-/
noncomputable section
namespace LiftPIR
open ShiftPIR

variable {X I : Type} [Fintype X] [DecidableEq X]
variable {b : ℕ} {H : I → Finset X}

/-- The first side samples the uniform tape itself, the second sends the shift. -/
def ofShift (F : Coeff H b) (ok : hasShift F) :
    Scheme (Word X) Unit (Query H) (Query H) (Small X b) where
  query := fun x r i => singleView H i.isSome x r
  coeff := fun x _ _ a => mono x a.val
  answer := fun _ D q => answer F D q
  linear := fun _ D E q a => congrFun (answer_add F D E q) a
  correct := by
    intro x r D
    rw [Fintype.sum_option, Fintype.sum_unique (ι := Unit)]
    have h := pir_correct F ok D x r
    simpa only [decode, singleView, Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, if_false, if_true, mul_comm] using h
  privacy := by
    intro h x y
    rcases h with _ | ⟨⟩
    · obtain ⟨π,hπ⟩ := couple H true x y
      refine ⟨π, ?_⟩
      intro t i hi
      rcases i with _|⟨⟩
      · exact (hi rfl).elim
      · exact hπ t
    · obtain ⟨π,hπ⟩ := couple H false x y
      refine ⟨π, ?_⟩
      intro t i hi
      rcases i with _|⟨⟩
      · exact hπ t
      · exact (hi rfl).elim

/-- Padding and re-encoding of the client message. -/
def Scheme.recode {Y Q R B U : Type} [Fintype I] [Fintype B]
    (P : Scheme Y I Q R B) (e : Pad Q U) : Scheme Y I U R B where
  query := fun x r i => e.put (P.query x r i)
  coeff := P.coeff
  answer := fun i D q => P.answer i D (e.read q)
  linear := fun i D E q a => P.linear i D E (e.read q) a
  correct := by
    intro x r D
    simp only [e.cancel, P.correct]
  privacy := by
    intro h x y
    obtain ⟨π,hπ⟩ := P.privacy h x y
    exact ⟨π,fun t i hi => congrArg e.put (hπ t i hi)⟩

def embedBits {Q : Type} [Fintype Q] {q : ℕ} [Nonempty Q]
    (hq : Fintype.card Q ≤ 2^q) : Pad Q (Bits q) := by
  rw [← bits_card] at hq
  let f := Classical.choice (Function.Embedding.nonempty_of_card_le hq)
  exact ⟨f,Function.invFun f,Function.leftInverse_invFun f.injective⟩

/-- Bit-level resource bounds sufficient to bootstrap the general compiler. -/
theorem shift_available {n q : ℕ} [Fintype I] [DecidableEq I]
    {A : I → Finset (Fin n)} (F : Coeff A b) (ok : hasShift F)
    (hq : (∑ i, 2^(A i).card) ≤ q) :
    Available 0 n q (∑ j ∈ Finset.range (b+1), n.choose j) := by
  classical
  have hlen : Fintype.card (Query A) ≤ 2^q := by
    rw [Fintype.card_fun, ZMod.card, query_bits]
    exact Nat.pow_le_pow_right (by decide) hq
  refine ⟨Query A, Small (Fin n) b, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact ⟨⟨∅,by simp⟩⟩
  · rw [answer_bits, Fintype.card_fin]
  · exact ⟨(ofShift F ok).recode (embedBits hlen)⟩

/-- The sole required combinatorial data consist of two-server shift
polynomials with explicit coordinate budgets. -/
def ShiftFamily : Prop :=
  ∀ k : ℕ, 0 < k → ∃ C : ℕ, 0 < C ∧
    ∀ n : ℕ, 0 < n → ∃ (s b : ℕ) (A : Fin s → Finset (Fin n)) (F : Coeff A b),
      hasShift F ∧ (∑ i, 2 ^ (A i).card) ≤ C*n ∧
      (∑ j ∈ Finset.range (b+1), n.choose j)^k ≤ C*2^n

theorem from_shift_family (fam : ShiftFamily) (d : ℕ) : Short d := by
  apply arbitrarily_many _ d
  intro k hk
  obtain ⟨C,hC,F⟩ := fam k hk
  refine ⟨C,hC,?_⟩
  intro n hn
  obtain ⟨s,b,A,G,hG,hq,hb⟩ := F n hn
  exact ⟨C*n,_,by simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ C from hC),
    le_rfl,hb,shift_available G hG hq⟩

end LiftPIR
