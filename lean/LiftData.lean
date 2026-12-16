import ShiftWitness

/-!
The separate finite combinatorial input to the short-query family.
The exponent analysis uses only these inequalities and the witness axioms.
-/

namespace LiftPIR

def Designs : Prop :=
  ∀ K : ℕ, 6 < K → ∃ d : ℕ, ∀ n : ℕ, K ≤ n →
    ∃ (t s : ℕ) (A : Fin s → Finset (Fin n)),
      0 < t ∧ K*(t-1) ≤ n ∧ s ≤ 2*t+1 ∧ Odd s ∧
      (∀ i, (A i).card ≤ d) ∧ ShiftPIR.Coverage A (3*t) ∧
      Nonempty (ShiftPIR.Witness A)

end LiftPIR
