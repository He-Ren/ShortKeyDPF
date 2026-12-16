import EdgePrivacy
import VectorSecurity
import Lift

/-!
Concrete vector DPF adapter over binary vectors with arbitrary finite
coordinate and query types.  Both index codings are supplied as bijections.
-/
noncomputable section
namespace EdgeVector
open NestedDPF NestedDPF.Tree VectorTree LiftPIR TreePRG
variable {κ B q : ℕ} {Q J : Type}

abbrev Key (κ B : ℕ) := Root κ × CW κ B
abbrev Coins (κ : ℕ) := Root κ × Root κ

def fromBool (b : Bool) : Bit := if b then 1 else 0
def toBool (b : Bit) := decide (b = 1)

theorem from_xor (a b : Bool) : fromBool (a ^^ b) = fromBool a + fromBool b := by
  cases a <;> cases b <;> decide

theorem from_to : ∀ x : Bit, fromBool (toBool x) = x := by decide

def encode (e : J ≃ Fin B) (v : J → Bit) : Payload B :=
  fun i => toBool (v (e.symm i))

def decode (e : J ≃ Fin B) (v : Payload B) : J → Bit :=
  fun i => fromBool (v (e i))

theorem decode_encode (e : J ≃ Fin B) (v : J → Bit) :
    decode e (encode e v) = v := by
  funext j
  simp [decode, encode, from_to]

variable (G : Long κ B) (c : Q ≃ Root q) (e : J ≃ Fin B)

def keys (a : Q) (v : J → Bit) (r : Coins κ) : Key κ B × Key κ B :=
  let w := gen G (encode e v) (bits (c a)) ⟨r.1,false⟩ ⟨r.2,true⟩
  ((r.1,w), (r.2,w))

def DPF : Edge.Two Q (J → Bit) (Key κ B) (Coins κ) where
  gen := keys G c e
  left k x := decode e (eval G k.2 (c x) ⟨k.1,false⟩)
  right k x := decode e (eval G k.2 (c x) ⟨k.1,true⟩)

theorem correct [DecidableEq Q] : Edge.CorrectTwo (DPF G c e) := by
  intro a v r x
  have h := congrArg (decode e) (VectorTree.correct G (encode e v) (c a) (c x) r.1 r.2)
  funext j
  have z := congrFun h j
  by_cases eq : x = a
  · subst x
    simp only [if_true, decode_encode] at z ⊢
    simpa only [DPF, keys, decode, from_xor, Pi.add_apply] using z
  · simp only [Equiv.apply_eq_iff_eq, if_neg (Ne.symm eq), if_neg eq] at z ⊢
    have zz : fromBool false = 0 := rfl
    simpa only [DPF, keys, decode, from_xor, Pi.add_apply, Pi.zero_apply, zz] using z

def wire (k : Key κ B) := serialize k.2 k.1

theorem length_key (a : Q) (v : J → Bit) (r : Coins κ) (side : Bool) :
    (wire (Edge.endpoint side ((DPF G c e).gen a v r))).length =
      κ + q*(κ+2) + B := by
  cases side <;> apply VectorTree.wire

variable {U : Type} [Fintype U]

def prgTest (right : Bool) (msg : U → Bool → Q × (J → Bit))
    (judge : U → Key κ B → Bool) (b : Bool) (s : Sample κ B) : ℚ :=
  avg fun u =>
    VectorSecurity.reduction G right (c (msg u b).1) (encode e (msg u b).2)
      (fun r w => judge u (r,w)) s

theorem range [Nonempty U] (right : Bool) (msg : U → Bool → Q × (J → Bit))
    (judge : U → Key κ B → Bool) (b : Bool) (s : Sample κ B) :
    0 ≤ prgTest G c e right msg judge b s ∧ prgTest G c e right msg judge b s ≤ 1 := by
  unfold prgTest
  exact ⟨(avg_const (A := U) 0).symm.le.trans (avg_mono fun _ =>
    (VectorSecurity.reduction_range _ _ _ _ _ _).1),
    (avg_mono (g := fun _ : U => (1 : ℚ)) fun _ =>
      (VectorSecurity.reduction_range _ _ _ _ _ _).2).trans (avg_const (A := U) 1).le⟩

theorem scale (right : Bool) (msg : U → Bool → Q × (J → Bit))
    (judge : U → Key κ B → Bool) (b : Bool) :
    Edge.experiment (DPF G c e) right msg (fun u k => VectorSecurity.yes (judge u k)) b -
      avg (fun u => avg (fun r => VectorSecurity.ideal q (fun w => judge u (r,w)))) =
      ((q : ℚ)+1) * VectorSecurity.gap G (prgTest G c e right msg judge b) := by
  let F := fun u => VectorSecurity.reduction G right (c (msg u b).1) (encode e (msg u b).2)
      (fun r w => judge u (r,w))
  have mix : VectorSecurity.gap G (prgTest G c e right msg judge b) =
      avg fun u => VectorSecurity.gap G (F u) := by
    unfold VectorSecurity.gap prgTest
    dsimp only [F]
    rw [avg_sub, avg_comm (fun r u => F u (G r)), avg_comm (fun s u => F u s)]
  have mul (f : U → ℚ) (a : ℚ) :
      a * avg f = avg (fun u => a * f u) := by
    unfold avg
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [mix, mul]
  unfold Edge.experiment
  rw [← avg_sub]
  apply congrArg avg
  funext u
  rw [avg_prod]
  dsimp only [F]
  rw [← VectorSecurity.scale, ← VectorSecurity.single_key]
  cases right <;> rfl

theorem gap_bound (right : Bool) (msg : U → Bool → Q × (J → Bit))
    (judge : U → Key κ B → Bool) (δ : ℚ)
    (bd : ∀ b, |VectorSecurity.gap G (prgTest G c e right msg judge b)| ≤ δ) :
    Edge.challengeGap (DPF G c e) right msg (fun u k => VectorSecurity.yes (judge u k)) ≤
      2 * ((q : ℚ)+1) * δ := by
  have neg := scale G c e right msg judge false
  have pos := scale G c e right msg judge true
  have m : 0 ≤ (q:ℚ)+1 := by positivity
  unfold Edge.challengeGap
  rw [abs_le]
  have lb := mul_le_mul_of_nonneg_left (abs_le.mp (bd false)).1 m
  have ub := mul_le_mul_of_nonneg_left (abs_le.mp (bd false)).2 m
  have lb' := mul_le_mul_of_nonneg_left (abs_le.mp (bd true)).1 m
  have ub' := mul_le_mul_of_nonneg_left (abs_le.mp (bd true)).2 m
  constructor <;> linarith

end EdgeVector
