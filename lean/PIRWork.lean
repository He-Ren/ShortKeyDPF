import EdgeWork
import EdgeStretch
import LiftCover
import Mathlib.Data.Fintype.Powerset

/-! Finite loop counts. Each conditional-expectation trial sweeps a padded
set of candidate obstructions. For a split, one vector lookup fills a row. -/

noncomputable section
namespace PIRWork
open Finset NestedDPF NestedDPF.Tree TreePRG VectorTree

/-- All subsets S are visited. Non-majorities may be skipped after the test. -/
theorem cover_trials (s D n g : ℕ) :
    ((univ : Finset (Fin s × Fin D × Fin n)) ×ˢ
      LiftPIR.Cover.witnesses s n g).card = s*D*n*(2^s * n.choose g) := by
  simp [LiftPIR.Cover.witnesses, card_product, card_powersetCard, mul_assoc]

/-- S ranges over group subsets, V over subsets of the incidences. -/
abbrev Entry (s h : ℕ) := Finset (Fin s) × Finset (Fin h)

theorem parity_entries (s h : ℕ) :
    Fintype.card (Entry s h) = 2^(s+h) := by simp [Entry, pow_add]

/-- A butterfly is indexed by a distinguished incidence, S, and a subset
of the other h-1 incidences, indexed in the residual order. -/
theorem parity_sweep (s h : ℕ) :
    Fintype.card (Fin h × Entry s (h-1)) = h * 2^(s+(h-1)) := by
  rw [Fintype.card_prod, Fintype.card_fin, parity_entries]

/-- Enumerate vectors once and reuse all their coordinates. -/
def tabulate {α β : Type} [Fintype α] (f : α → β) : List (α × β) :=
  (univ : Finset α).toList.map (fun a => (a, f a))

theorem tabulate_spec {α β : Type} [Fintype α] (f : α → β) (a : α) (b : β) :
    (a,b) ∈ tabulate f ↔ b = f a := by
  simp [tabulate, eq_comm]

theorem tabulate_count {α β : Type} [Fintype α] (f : α → β) :
    (tabulate f).length = Fintype.card α := by simp [tabulate]

/-- Rows used in server splitting, cached public weights, or all inputs
of a one-bit PIR server. -/
theorem table_size {β : Type} (q n C : ℕ) (f : (Fin q → Bool) → β)
    (hq : q ≤ C*n) : (tabulate f).length = 2^q ∧ 2^q ≤ (2^n)^C := by
  rw [tabulate_count, ← pow_mul, Nat.mul_comm n C]
  exact ⟨by simp [Fintype.card_fun], Nat.pow_le_pow_right (by decide) hq⟩

theorem weight_cache {β : Type} (m q : ℕ) (f : Fin m × (Fin q → Bool) → β) :
    (tabulate f).length = m * 2^q := by
  simp [tabulate_count, Fintype.card_fun]

variable {κ B : ℕ} {α : Type} (G : Expand κ)

/-- Retain a child seed and reuse the same expansion for the emitted block. -/
def expandTrace : (r : ℕ) → Root κ → EdgeStretch.Output κ r × ℕ
  | 0, s => ((G s, fun i => Fin.elim0 i), 1)
  | r+1, s =>
    let b := G s
    let z := expandTrace r (b false).seed
    (EdgeStretch.push (EdgeStretch.spare b) z.1, z.2 + 1)

theorem expand_spec (r : ℕ) (s : Root κ) :
    expandTrace G r s = (EdgeStretch.stretch G r s, r+1) := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih => simp only [expandTrace, ih, EdgeStretch.stretch]

/-- Interpret the existing adaptive tree programs with base-generator calls. -/
def run : {d : ℕ} → EdgeWork.Calls κ B α d → α × ℕ
  | _, .done a => (a, 0)
  | _, .ask s k =>
    let z := expandTrace G (EdgeStretch.rounds κ B) s
    let r := run (k (EdgeStretch.trim B z.1))
    (r.1, z.2 + r.2)

theorem run_spec {d : ℕ} (p : EdgeWork.Calls κ B α d) :
    run G p = (EdgeWork.run (EdgeStretch.long G B) p,
      d * (EdgeStretch.rounds κ B + 1)) := by
  induction p with
  | done => simp [run, EdgeWork.run]
  | ask s k ih =>
    simp only [run, expand_spec, ih, EdgeWork.run, EdgeStretch.long, Nat.succ_mul]
    rw [Nat.add_comm (EdgeStretch.rounds κ B + 1)]

theorem batch_calls {I : Type} [Fintype I] (d : I → ℕ)
    (programs : ∀ i, EdgeWork.Calls κ B α (d i)) :
    (∑ i, (run G (programs i)).2) =
      (∑ i, EdgeWork.depth (programs i)) * (EdgeStretch.rounds κ B + 1) := by
  simp only [run_spec, EdgeWork.depth, sum_mul]

end PIRWork

#print axioms PIRWork.cover_trials
#print axioms PIRWork.parity_entries
#print axioms PIRWork.parity_sweep
#print axioms PIRWork.tabulate_spec
#print axioms PIRWork.table_size
#print axioms PIRWork.weight_cache
#print axioms PIRWork.expand_spec
#print axioms PIRWork.run_spec
#print axioms PIRWork.batch_calls
