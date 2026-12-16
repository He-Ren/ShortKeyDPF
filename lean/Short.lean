import ShiftBellman
import LiftDomain
import LiftCover
import LiftFamily
import EdgePaper

/-! End-to-end theorems. The combinatorial designs and their parity
witnesses are produced internally, with no residual oracle for PIR. -/
namespace Paper

theorem designs : LiftPIR.Designs := by
  intro K hK
  obtain ⟨d,hd⟩ := LiftPIR.cover_exists K hK
  refine ⟨d,fun n hn => ?_⟩
  obtain ⟨t,s,A,h1,h2,h3,h4,h5,h6⟩ := hd n hn
  let f := Fintype.equivFin (Fin s × Fin n)
  let rank := fun u => (f u).val
  have inj : Function.Injective rank := fun _ _ e => f.injective (Fin.ext e)
  obtain ⟨W,_⟩ := Cells.BF.witness A rank inj
  exact ⟨t,s,A,h1,h2,h3,h4,h5,h6,⟨W⟩⟩

theorem short (d : ℕ) : LiftPIR.Short d :=
  LiftPIR.short_from_designs designs d

theorem short_at (d : ℕ) : LiftPIR.ShortAt d :=
  LiftPIR.arbitrary_lengths (short d)

theorem edge (d k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∃ q B : ℕ, n ≤ q ∧ q ≤ C*n ∧
      B^k ≤ C*2^n ∧ LiftEdge.Verified d n q B :=
  LiftEdge.full d (short d) k hk

end Paper
