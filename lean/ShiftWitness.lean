import ShiftPIR

/-!
Parity-weighted assignments.  A witness contains the marginal and local
admissibility conditions, never the polynomial shift identity.
-/
namespace ShiftPIR

open Finset

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

def restrict (R : Finset I) (U : I → Finset X) : I → Finset X :=
  fun i => if i ∈ R then U i else ∅

structure Witness (H : I → Finset X) where
  μ : Finset I → (I → Finset X) → Bit
  empty : ∀ U, μ ∅ U = if U = (fun _ => ∅) then 1 else 0
  legal : ∀ S U, μ S U ≠ 0 → ∀ i, U i ⊆ H i
  disjoint : ∀ S U, μ S U ≠ 0 → (↑S : Set I).PairwiseDisjoint U
  missing : ∀ S U, μ S U ≠ 0 → (S.biUnion H \ S.biUnion U).card ≤ S.card - 1
  project : ∀ S R, R ⊆ S → ∀ V,
    ∑ U ∈ univ.filter (fun U => restrict R U = V), μ S U = μ R V

def Coverage (H : I → Finset X) (b : ℕ) : Prop :=
  ∀ S : Finset I, Fintype.card I < 2 * S.card →
    (univ \ S.biUnion H).card + (S.card - 1) ≤ b

end ShiftPIR
