import EdgeDirect
import EdgeRetrieve
import LiftPoly

/-!
A single end-to-end theorem for the directed-edge construction.
The compiler consumes the proved PIR family. All statements below
use actual serialized messages and the bit-level decoder.
-/
noncomputable section
namespace EdgeResult
open LiftPIR EdgeRetrieve VectorTree

variable {κ d n q B : ℕ} {X I J T Q Z : Type}

section Privacy
variable [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Fintype T] [Fintype Z]
variable (G : Long κ B) (c : Q ≃ NestedDPF.Root q) (e : J ≃ Fin B)
variable (P : Scheme X I Q T J) (p : Edge.Pivot (Slots I)) (h : Slots I)

theorem privacy (pick : Z → Bool → X × Bit) (test : Judge I Z) (δ : ℚ)
    (bd : EdgeDirect.Bounds G c e (LiftEdge.client P) p h (adversary κ B h pick test) δ) :
    |game G c e P p h pick test false - game G c e P p h pick test true| ≤
      4 * ((Fintype.card (Slots I) - 1 : ℕ) : ℚ) * ((q : ℚ) + 1) * δ := by
  rw [game_eq, game_eq]
  exact EdgeDirect.security G c e (LiftEdge.client P) p h _ (LiftEdge.privacy P h) δ bd

theorem pir_privacy (pick : Z → Bool → X) (test : Judge I Z) (δ : ℚ)
    (bd : EdgeDirect.Bounds G c e (LiftEdge.client P) p h
      (adversary κ B h (fun z b => (pick z b,1)) test) δ) :
    |game G c e P p h (fun z b => (pick z b,1)) test false -
      game G c e P p h (fun z b => (pick z b,1)) test true| ≤
      4 * ((Fintype.card (Slots I) - 1 : ℕ) : ℚ) * ((q : ℚ) + 1) * δ :=
  privacy G c e P p h _ test δ bd

end Privacy

/-- With the scheme, pivot and codings fixed, the same parameters work
at every seed length and for arbitrary deterministic expanders. Only
the privacy clause invokes bounds on one-sample distinguishing tests. -/
def Guarantees [Fintype I] [Fintype T] [Fintype J] [DecidableEq I] [DecidableEq J]
    (P : Scheme (Bits n) I (Bits q) T J) (p : Edge.Pivot (Slots I))
    (c : Bits q ≃ NestedDPF.Root q) (e : J ≃ Fin B) : Prop :=
  ∀ (κ : ℕ) (G : Long κ B),
    (∀ (a : Bits n × Bit) (t : T) (m : Masks I J) (r : Rand I κ),
      (∀ x : Bits n, (∑ i, EdgeRetrieve.eval G c e P i
        (EdgeRetrieve.gen G c e P p a t m r i) x) = if x = a.1 then a.2 else 0) ∧
      (∀ i, (EdgeRetrieve.gen G c e P p a t m r i).length =
        2 * (Fintype.card (Slots I) - 1) * (κ + q*(κ+2) + B))) ∧
    (∀ (a : Bits n) (t : T) (m : Masks I J) (r : Rand I κ),
      (∀ db : Bits n → Bit, (∑ i, EdgeVector.fromBool (answer G c e P i
        (EdgeRetrieve.gen G c e P p (a,1) t m r i) db)) = db a) ∧
      (∑ i, ((EdgeRetrieve.gen G c e P p (a,1) t m r i).length + 1)) =
        Fintype.card (Slots I) * (2 * (Fintype.card (Slots I) - 1) * (κ + q*(κ+2) + B) + 1)) ∧
    (∀ (Z : Type) [Fintype Z] (h : Slots I) (pick : Z → Bool → Bits n × Bit)
        (test : Judge I Z) (δ : ℚ),
      EdgeDirect.Bounds G c e (LiftEdge.client P) p h (adversary κ B h pick test) δ →
      |game G c e P p h pick test false - game G c e P p h pick test true| ≤
        4 * ((Fintype.card (Slots I) - 1 : ℕ) : ℚ) * ((q : ℚ) + 1) * δ)

theorem guarantees [Fintype I] [Fintype T] [Fintype J] [DecidableEq I] [DecidableEq J]
    (P : Scheme (Bits n) I (Bits q) T J) (p : Edge.Pivot (Slots I))
    (c : Bits q ≃ NestedDPF.Root q) (e : J ≃ Fin B) : Guarantees P p c e := by
  intro κ G
  refine ⟨?_,?_,?_⟩
  · intro a t m r
    exact ⟨dpf G c e P p a t m r, key_length G c e P p a t m r⟩
  · intro a t m r
    exact ⟨pir G c e P p a t m r, communication G c e P p a t m r⟩
  · intro Z fZ h pick test δ bd
    exact privacy G c e P p h pick test δ bd

def Verified (d n q B : ℕ) : Prop :=
  Fintype.card (Bits n) = 2^n ∧ Fintype.card (Slots (Retained d)) = d+2 ∧
  ∃ (T J : Type) (ft : Fintype T) (fj : Fintype J)
    (di : DecidableEq (Retained d)) (dj : DecidableEq J),
    Nonempty T ∧ Nonempty J ∧
    ∃ (P : @Scheme (Bits n) (Retained d) (Bits q) T J (retainedFT d) fj)
      (p : Edge.Pivot (Slots (Retained d))) (c : Bits q ≃ NestedDPF.Root q) (e : J ≃ Fin B),
      @Guarantees n q B (Retained d) J T (retainedFT d) ft fj di dj P p c e

theorem upgrade (h : LiftEdge.Verified d n q B) : Verified d n q B := by
  obtain ⟨parties,T,J,ft,fj,di,dj,ht,hj,P,p,c,e,_⟩ := h
  exact ⟨bits_card n,parties,T,J,ft,fj,di,dj,ht,hj,P,p,c,e,guarantees P p c e⟩

/-- For m = d + 2 parties, any fixed positive inverse exponent k and all
n ≥ 1. The last inequality covers all polynomial-size domains at once. -/
theorem full (d k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∃ q B : ℕ, n ≤ q ∧ q ≤ C*n ∧
      B^k ≤ C*2^n ∧ Verified d n q B ∧
      ∀ κ : ℕ, 1 ≤ κ → 2^n ≤ κ^k →
        2*(d+1)*(κ + q*(κ+2) + B) ≤ 2*(d+1)*(1+4*C)*κ*n := by
  obtain ⟨C,hC,H⟩ := Paper.edge_poly d k hk
  refine ⟨C,hC,?_⟩
  intro n hn
  obtain ⟨q,B,h1,h2,h3,h4,h5⟩ := H n hn
  exact ⟨q,B,h1,h2,h3,upgrade h4,h5⟩

end EdgeResult
