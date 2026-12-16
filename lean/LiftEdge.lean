import LiftBounds
import Edge

/-!
Bridge from full-threshold linear information-theoretic PIR to the
input hypotheses of the directed edge compiler. Both position and
point payload are part of the DPF message.
-/
namespace LiftEdge
open Finset LiftPIR
variable {X I Q T J : Type} [Fintype I] [Fintype J]

def client (P : Scheme X I Q T J) :
    Edge.Client (Slots I) Q (J → Bit) (X × Bit) T where
  qry a t := P.query a.1 t
  payload a t i j := a.2 * P.coeff a.1 t i j

variable [DecidableEq X]

def unitDatabase (x : X) : X → Bit := fun a => if x = a then 1 else 0

def goal (a : X × Bit) (x : X) : Bit := if x = a.1 then a.2 else 0

def weights (P : Scheme X I Q T J) :
    Edge.Weights (Slots I) X Q (J → Bit) Bit :=
  fun i x v =>
    { toFun := fun w => ∑ j, w j * P.answer i (unitDatabase x) v j
      map_zero' := by simp
      map_add' := by
        intro u w
        simp only [Pi.add_apply, add_mul, sum_add_distrib] }

theorem correct (P : Scheme X I Q T J) : Edge.CorrectPIR (client P) (weights P) goal := by
  intro a t x
  change (∑ i, ∑ j, (a.2 * P.coeff a.1 t i j) *
    P.answer i (unitDatabase x) (P.query a.1 t i) j) = _
  simp only [mul_assoc, ← mul_sum]
  rw [P.correct]
  simp [unitDatabase, goal, mul_ite]

omit [DecidableEq X] in
theorem privacy (P : Scheme X I Q T J) (h : Slots I) : Edge.PrivatePIR (client P) h :=
  fun a b => P.privacy h a.1 b.1

theorem compiled [Fintype Q] [DecidableEq Q] [DecidableEq I] {K R : Type}
    (P : Scheme X I Q T J) {D : Edge.Two Q (J → Bit) K R} (ok : Edge.CorrectTwo D)
    (p : Edge.Pivot (Slots I)) (a : X × Bit) (t : T) (m : Edge.Pads (Slots I) (J → Bit))
    (r : Edge.Coins (Slots I) R) (x : X) :
    let k := Edge.generate D (Edge.inputs p ((client P).qry a t) ((client P).payload a t) m) r
    (∑ i, Edge.eval D (weights P) i x (Edge.distribute k i)) = goal a x :=
  Edge.reconstruct ok (correct P) p a t m r x

end LiftEdge
