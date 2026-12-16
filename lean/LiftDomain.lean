import LiftFamily
import Mathlib.Data.Nat.Log

/-!
Arbitrary database lengths and a counting lower bound on the upload
of any protocol with deterministic local responses.
-/

noncomputable section
namespace LiftPIR
open Finset
variable {X Y I Q R B : Type} [Fintype I] [Fintype B]

/-- Extend by zero outside the embedded address space. -/
def extend (e : X ↪ Y) (D : X → Bit) : Y → Bit := by
  classical
  exact fun y => if h : ∃ x, e x = y then D (Classical.choose h) else 0

theorem extend_get (e : X ↪ Y) (D : X → Bit) (x : X) :
    extend e D (e x) = D x := by
  classical
  have h : ∃ z, e z = e x := ⟨x,rfl⟩
  unfold extend
  rw [dif_pos h, e.injective (Classical.choose_spec h)]

theorem extend_add (e : X ↪ Y) (D E : X → Bit) :
    extend e (D+E) = extend e D + extend e E := by
  funext y
  simp only [extend, Pi.add_apply]
  split <;> simp

/-- Reuse all tape couplings and all response coordinates. -/
def Scheme.restrictTo (P : Scheme Y I Q R B) (e : X ↪ Y) : Scheme X I Q R B where
  query := fun x => P.query (e x)
  coeff := fun x => P.coeff (e x)
  answer := fun i D => P.answer i (extend e D)
  linear := by
    intro i D E q b
    rw [extend_add, P.linear]
  correct := by
    intro x r D
    rw [P.correct, extend_get]
  privacy := fun h x y => P.privacy h (e x) (e y)

/-- Every database is determined by the table of all possible replies. -/
def Scheme.responseTable (P : Scheme X I Q R B) (D : X → Bit) :
    Slots I × Q × B → Bit := fun u => P.answer u.1 D u.2.1 u.2.2

theorem Scheme.table_injective [Nonempty R] (P : Scheme X I Q R B) :
    Function.Injective P.responseTable := by
  intro D E h
  obtain ⟨r⟩ := (inferInstance : Nonempty R)
  funext x
  rw [← P.correct x r D, ← P.correct x r E]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro b _
  exact congrArg (P.coeff x r i b * ·) (congrFun h (i,P.query x r i,b))

theorem Scheme.counting [Nonempty R] [Fintype X] [Fintype Q] (P : Scheme X I Q R B) :
    Fintype.card X ≤ Fintype.card (Slots I) * Fintype.card Q * Fintype.card B := by
  classical
  have h := Fintype.card_le_of_injective _ P.table_injective
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, ← Nat.mul_assoc] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

def AvailableAt (d N q b : ℕ) : Prop :=
  ∃ (R B : Type) (_fr : Fintype R) (fb : Fintype B),
    Nonempty R ∧ Nonempty B ∧ @Fintype.card B fb = b ∧
    Nonempty (@Scheme (Fin N) (Retained d) (Bits q) R B (retainedFT d) fb)

variable {d N n q b : ℕ}

theorem available_at (P : Available d n q b) (h : N ≤ 2^n) :
    AvailableAt d N q b := by
  obtain ⟨R,B,fR,fB,hR,hB,hc,⟨p⟩⟩ := P
  have hh : Fintype.card (Fin N) ≤ Fintype.card (Bits n) := by
    rw [Fintype.card_fin, bits_card]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hh
  exact ⟨R,B,fR,fB,hR,hB,hc,⟨p.restrictTo e⟩⟩

theorem AvailableAt.lower (P : AvailableAt d N q b) : N ≤ (d+2) * 2^q * b := by
  obtain ⟨R,B,_fR,fB,hR,_hB,hc,⟨p⟩⟩ := P
  letI := fB
  have h := p.counting
  rw [Fintype.card_fin, parties, bits_card, hc] at h
  exact h

theorem Available.lower (P : Available d n q b) : 2^n ≤ (d+2) * 2^q * b :=
  (available_at P le_rfl).lower

def ShortAt (d : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ C : ℕ, 0 < C ∧
    ∀ N : ℕ, 2 ≤ N → ∃ q b : ℕ, Nat.clog 2 N ≤ q ∧ q ≤ C * Nat.clog 2 N ∧
      b^k ≤ 2*C*N ∧ AvailableAt d N q b

theorem arbitrary_lengths (P : Short d) : ShortAt d := by
  intro k hk
  obtain ⟨C,hC,hP⟩ := P k hk
  refine ⟨C,hC,?_⟩
  intro N hN
  have hn := Nat.clog_pos (by decide : 1 < 2) hN
  have hl : 2^(Nat.clog 2 N) ≤ 2*N := by
    have ht := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hN
    have hm := Nat.mul_le_mul_left 2 ht.le
    rw [Nat.mul_comm 2 (2^_), ← Nat.pow_succ, Nat.succ_pred_eq_of_pos hn] at hm
    exact hm
  obtain ⟨q,b,hq,hq',hb,ha⟩ := hP _ hn
  refine ⟨q,b,hq,hq',?_,available_at ha (Nat.le_pow_clog (by decide) _)⟩
  exact (hb.trans (Nat.mul_le_mul_left C hl)).trans_eq (by ring)

theorem short_at_from_designs (D : Designs) (d : ℕ) : ShortAt d :=
  arbitrary_lengths (short_from_designs D d)

end LiftPIR
