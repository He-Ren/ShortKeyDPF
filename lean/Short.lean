import ShiftBellman
import LiftDomain
import LiftCover
import LiftFamily
import EdgePaper

/-! End-to-end theorems. The combinatorial designs and their parity
witnesses are produced internally, with no residual oracle for PIR. -/
namespace Paper

theorem designs_width (K : ℕ) (hK : 6 < K) (n : ℕ) (hn : K ≤ n) :
    ∃ (t s : ℕ) (A : Fin s → Finset (Fin n)),
      0 < t ∧ K*(t-1) ≤ n ∧ s ≤ 2*t+1 ∧ Odd s ∧
      (∀ i, (A i).card ≤ K*LiftPIR.Cover.blocks K) ∧ ShiftPIR.Coverage A (3*t) ∧
      Nonempty (ShiftPIR.Witness A) := by
  obtain ⟨t,s,A,h1,h2,h3,h4,h5,h6⟩ := LiftPIR.cover_width K hK n hn
  let f := Fintype.equivFin (Fin s × Fin n)
  let rank := fun u => (f u).val
  have inj : Function.Injective rank := fun _ _ e => f.injective (Fin.ext e)
  obtain ⟨W,_⟩ := Cells.BF.witness A rank inj
  exact ⟨t,s,A,h1,h2,h3,h4,h5,h6,⟨W⟩⟩

theorem designs : LiftPIR.Designs := fun K hK =>
  ⟨K*LiftPIR.Cover.blocks K,designs_width K hK⟩

/-- Explicit upload multiplier for the binary two-server scheme. -/
def C₂ (k : ℕ) :=
  let K := LiftPIR.threshold k
  5*2^(K * LiftPIR.Cover.blocks K) + 2^K

theorem short_two (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    ∃ B : ℕ, B^k ≤ 2^n ∧ LiftPIR.Available 0 n (C₂ k*n) B := by
  obtain ⟨s,b,A,F,hF,hq,hb⟩ := LiftPIR.design_at hk
    (designs_width _ (LiftPIR.threshold_large hk)) n hn
  exact ⟨_,hb,LiftPIR.shift_available F hF hq⟩

theorem short (d : ℕ) : LiftPIR.Short d :=
  LiftPIR.short_from_designs designs d

theorem short_at (d : ℕ) : LiftPIR.ShortAt d :=
  LiftPIR.arbitrary_lengths (short d)

theorem edge (d k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∃ q B : ℕ, n ≤ q ∧ q ≤ C*n ∧
      B^k ≤ C*2^n ∧ LiftEdge.Verified d n q B :=
  LiftEdge.full d (short d) k hk

end Paper
