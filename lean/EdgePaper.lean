import LiftEdge
import EdgeFinal

/-!
One existential statement joins the parameters of the linear PIR family
to correctness, serialized key length and the concrete PRG reduction.
The scheme, codings and pivot are fixed before the PRG is chosen.
-/
noncomputable section
namespace LiftEdge
open LiftPIR EdgeVector VectorTree NestedDPF

variable {d n q B : ℕ} {I T J : Type}

def Guarantees [Fintype I] [Fintype T] [Fintype J] [DecidableEq I] [DecidableEq J]
    (P : Scheme (Bits n) I (Bits q) T J) (p : Edge.Pivot (Slots I))
    (c : Bits q ≃ Root q) (e : J ≃ Fin B) : Prop :=
  ∀ (κ : ℕ) (G : Long κ B),
    (∀ (a : Bits n × Bit) (t : T) (m : Edge.Pads (Slots I) (J → Bit))
        (r : Edge.Coins (Slots I) (EdgeVector.Coins κ)),
      let msg := Edge.inputs p ((client P).qry a t) ((client P).payload a t) m
      let k := Edge.generate (DPF G c e) msg r
      (∀ x : Bits n, (∑ i, Edge.eval (DPF G c e) (weights P) i x (Edge.distribute k i)) =
        if x = a.1 then a.2 else 0) ∧
      (∀ i, (EdgeFinal.send i k).length =
        2 * (Fintype.card (Slots I) - 1) * (κ + q*(κ+2) + B))) ∧
    (∀ (Z : Type) [Fintype Z] (h : Slots I) (dummy : Bits q × (J → Bit))
        (A : EdgeFinal.Adversary (Slots I) (Key κ B) (Bits n × Bit) Z) (δ : ℚ),
      EdgeFinal.Bounds G c e (client P) p h dummy A δ →
      |Edge.real (client P) (DPF G c e) p h A.cast false -
        Edge.real (client P) (DPF G c e) p h A.cast true| ≤
      8 * ((Fintype.card (Slots I) - 1 : ℕ) : ℚ) * ((q : ℚ) + 1) * δ)

theorem guarantees [Fintype I] [Fintype T] [Fintype J] [DecidableEq I] [DecidableEq J]
    (P : Scheme (Bits n) I (Bits q) T J) (p : Edge.Pivot (Slots I))
    (c : Bits q ≃ Root q) (e : J ≃ Fin B) :
    Guarantees P p c e := by
  intro κ G
  constructor
  · intro a t m r
    exact ⟨fun x => EdgeFinal.correctness G c e (correct P) p a t m r x,
      fun i => EdgeFinal.length G c e i _ r⟩
  · intro Z fZ h dummy A δ bd
    exact EdgeFinal.security G c e p (privacy P h) dummy A δ bd

/-- An actual instance, including nonempty randomness and an exact query encoding. -/
def Verified (d n q B : ℕ) : Prop :=
  Fintype.card (Slots (Retained d)) = d+2 ∧
  ∃ (T J : Type) (ft : Fintype T) (fj : Fintype J)
    (di : DecidableEq (Retained d)) (dj : DecidableEq J),
    Nonempty T ∧ Nonempty J ∧
    ∃ (P : @Scheme (Bits n) (Retained d) (Bits q) T J (retainedFT d) fj)
      (p : Edge.Pivot (Slots (Retained d))) (c : Bits q ≃ Root q) (e : J ≃ Fin B),
      @Guarantees n q B (Retained d) T J (retainedFT d) ft fj di dj P p c e

theorem witness (h : Available d n q B) : Verified d n q B := by
  classical
  obtain ⟨T,J,ft,fj,ht,hj,hb,⟨P⟩⟩ := h
  letI := ft
  letI := fj
  letI : Nontrivial (Slots (Retained d)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [parties]; omega)
  let c : Bits q ≃ Root q := Fintype.equivFinOfCardEq (bits_card q)
  let e : J ≃ Fin B := Fintype.equivFinOfCardEq hb
  exact ⟨parties d,T,J,ft,fj,inferInstance,inferInstance,ht,hj,P,Edge.pivot,c,e,
    guarantees P Edge.pivot c e⟩

/-- For each fixed number of parties and inverse exponent, the compiler
keeps q linear in n and B^k at most a constant times the domain size. -/
theorem full (d : ℕ) (hd : Short d) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧
      ∀ n : ℕ, 0 < n → ∃ q B : ℕ, n ≤ q ∧ q ≤ C*n ∧ B^k ≤ C*2^n ∧ Verified d n q B := by
  obtain ⟨C,hC,ok⟩ := hd k hk
  refine ⟨C,hC,?_⟩
  intro n hn
  obtain ⟨q,B,h1,h2,h3,P⟩ := ok n hn
  exact ⟨q,B,h1,h2,h3,witness P⟩

end LiftEdge
