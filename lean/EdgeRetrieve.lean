import EdgeWire
import LiftEdge

/-!
The compiled DPF and its one-round PIR application. Server input is a bit
string and the PIR response is a single Boolean. All proofs use the actual
decoder, including its handling of the two directions of an edge.
-/
noncomputable section
namespace EdgeRetrieve
open LiftPIR EdgeVector EdgeFinal VectorTree TreePRG
variable {κ B q : ℕ} {X I J T Q Z : Type}
variable [Fintype I] [Fintype J] [DecidableEq I]
variable (G : Long κ B) (c : Q ≃ NestedDPF.Root q) (e : J ≃ Fin B)
variable (P : Scheme X I Q T J) (p : Edge.Pivot (Slots I))

abbrev Masks (I J : Type) := Edge.Pads (Slots I) (J → Bit)
abbrev Rand (I : Type) (κ : ℕ) := Edge.Coins (Slots I) (EdgeVector.Coins κ)

def gen (a : X × Bit) (t : T) (m : Masks I J) (r : Rand I κ)
    (i : Slots I) : List Bool :=
  let C := LiftEdge.client P
  let z := Edge.inputs p (C.qry a t) (C.payload a t) m
  send i (Edge.generate (DPF G c e) z r)

theorem key_length (a : X × Bit) (t : T) (m : Masks I J) (r : Rand I κ) (i : Slots I) :
    (gen G c e P p a t m r i).length =
      2 * (Fintype.card (Slots I) - 1) * (κ + q*(κ+2) + B) :=
  EdgeFinal.length G c e i _ r

section Correct
variable [DecidableEq X] [DecidableEq Q] [Fintype Q]

def eval (i : Slots I) (l : List Bool) (x : X) : Bit :=
  Edge.eval (DPF G c e) (LiftEdge.weights P) i x (EdgeWire.parse κ B q i l)

theorem dpf (a : X × Bit) (t : T) (m : Masks I J) (r : Rand I κ) (x : X) :
    (∑ i, eval G c e P i (gen G c e P p a t m r i) x) = if x = a.1 then a.2 else 0 := by
  simp only [eval, gen, EdgeWire.parse_send]
  exact LiftEdge.compiled P (EdgeVector.correct G c e) p a t m r x

variable [Fintype X]

def answer (i : Slots I) (l : List Bool) (db : X → Bit) : Bool :=
  toBool (∑ x, db x * eval G c e P i l x)

theorem pir (a : X) (t : T) (m : Masks I J) (r : Rand I κ) (db : X → Bit) :
    (∑ i, fromBool (answer G c e P i (gen G c e P p (a,1) t m r i) db)) = db a := by
  simp only [answer, from_to]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, dpf]
  simp [mul_ite]

end Correct

theorem communication (a : X) (t : T) (m : Masks I J) (r : Rand I κ) :
    (∑ i, ((gen G c e P p (a,1) t m r i).length + 1)) =
      Fintype.card (Slots I) * (2 * (Fintype.card (Slots I) - 1) * (κ + q*(κ+2) + B) + 1) := by
  simp [key_length]

/-- Every coalition missing h can test its collection of serialized strings. -/
abbrev Judge (I Z : Type) := Z → (Slots I → Option (List Bool)) → Bool

def adversary (κ B : ℕ) (h : Slots I) (pick : Z → Bool → X × Bit) (test : Judge I Z) :
    Adversary (Slots I) (Key κ B) (X × Bit) Z :=
  ⟨pick, fun z v => test z (EdgeWire.view h v)⟩

variable [DecidableEq J] [Fintype Z] [Fintype T]
variable (h : Slots I) (dummy : Q × (J → Bit))

def game (pick : Z → Bool → X × Bit) (test : Judge I Z) (b : Bool) : ℚ :=
  avg fun z => avg fun t => avg fun m => avg fun r =>
    VectorSecurity.yes (test z (fun i =>
      if i = h then none else some (gen G c e P p (pick z b) t m r i)))

theorem game_eq (pick : Z → Bool → X × Bit) (test : Judge I Z) (b : Bool) :
    game G c e P p h pick test b =
    Edge.real (LiftEdge.client P) (DPF G c e) p h (adversary κ B h pick test).cast b := by
  simp only [game, Edge.real, adversary, Adversary.cast, EdgeWire.view_observe, gen]

theorem privacy (pick : Z → Bool → X × Bit) (test : Judge I Z) (δ : ℚ)
    (bd : Bounds G c e (LiftEdge.client P) p h dummy (adversary κ B h pick test) δ) :
    |game G c e P p h pick test false - game G c e P p h pick test true| ≤
      8 * ((Fintype.card (Slots I) - 1 : ℕ) : ℚ) * ((q : ℚ) + 1) * δ := by
  rw [game_eq, game_eq]
  exact EdgeFinal.security G c e p (LiftEdge.privacy P h) dummy _ δ bd

/-- The client uses point value one for both PIR challenges. -/
theorem pir_privacy (pick : Z → Bool → X) (test : Judge I Z) (δ : ℚ)
    (bd : Bounds G c e (LiftEdge.client P) p h dummy
      (adversary κ B h (fun z b => (pick z b,1)) test) δ) :
    |game G c e P p h (fun z b => (pick z b,1)) test false -
      game G c e P p h (fun z b => (pick z b,1)) test true| ≤
      8 * ((Fintype.card (Slots I) - 1 : ℕ) : ℚ) * ((q : ℚ) + 1) * δ :=
  privacy G c e P p h dummy _ test δ bd

end EdgeRetrieve
