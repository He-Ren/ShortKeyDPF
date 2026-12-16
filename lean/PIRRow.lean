import PIRPrivacy
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Ring
/-!
Local finite-field step for PIRPrivacy.  The row and residual are given as
finite sums of monomials over K.  The translation hypothesis has NO scaled
variables, no field division and no projected bits.  Under strict ordinary
degree bounds we derive the scaled identity also at z = 0, then the binary
folding identity of the paper.

The existence of row polynomials with the required gap is not asserted.
-/

namespace PIRRow

variable {K : Type} [Field K] {d : Nat}

structure Poly (K : Type) (d : Nat) where
  terms : Nat
  coeff : Fin terms → K
  exponent : Fin terms → Fin d → Nat

def Poly.deg (P : Poly K d) (i : Fin P.terms) := ∑ j, P.exponent i j

def Poly.below (P : Poly K d) (Q : Nat) := ∀ i, P.deg i < Q

def Poly.eval (P : Poly K d) (v : Fin d → K) :=
  ∑ i, P.coeff i * ∏ j, (v j)^(P.exponent i j)

def Poly.hom (P : Poly K d) (Q : Nat) (z : K) (v : Fin d → K) :=
  ∑ i, z^(Q - P.deg i) * (P.coeff i * ∏ j, (v j)^(P.exponent i j))

theorem hom_zero {P : Poly K d} {Q : Nat} (deg : P.below Q) (v : Fin d → K) :
    P.hom Q 0 v = 0 := by
  unfold Poly.hom
  apply Finset.sum_eq_zero
  intro i _
  rw [zero_pow (Nat.sub_pos_of_lt (deg i)).ne', zero_mul]

theorem hom_scale {P : Poly K d} {Q : Nat} (deg : P.below Q)
    (z : K) (v : Fin d → K) :
    P.hom Q z (fun j => z * v j) = z^Q * P.eval v := by
  unfold Poly.hom Poly.eval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h : z^(Q - P.deg i) * z^(∑ j, P.exponent i j) = z^Q := by
    rw [← pow_add, ← Poly.deg, Nat.sub_add_cancel (deg i).le]
  calc
    _ = (z^(Q - P.deg i) * z^(∑ j, P.exponent i j)) *
          (P.coeff i * ∏ j, v j ^ P.exponent i j) := by ring
    _ = _ := by rw [h]

/-- Homogenizing P(Z+b) = c + R(Z) at degree Q.
The scaled values are E + zb, so no division is used in the statement. -/
theorem homogeneous_translation {P R : Poly K d} {Q : Nat}
    (degP : P.below Q) (degR : R.below Q) (pos : 0 < Q)
    (b : Fin d → K) (c : K)
    (trans : ∀ X : Fin d → K, P.eval (fun i => X i + b i) = c + R.eval X)
    (z : K) (E : Fin d → K) :
    P.hom Q z (fun i => E i + z * b i) = z^Q * c + R.hom Q z E := by
  by_cases hz : z = 0
  · subst z
    rw [hom_zero degP, hom_zero degR, zero_pow pos.ne', zero_mul, zero_add]
  · let v := fun i => E i / z
    have left : (fun i => E i + z * b i) = (fun i => z * (v i + b i)) := by
      funext i
      rw [mul_add, show z * v i = E i from mul_div_cancel₀ _ hz]
    have right : R.hom Q z E = z^Q * R.eval v := by
      have eq : (fun i => z * v i) = E := by
        funext i
        exact mul_div_cancel₀ _ hz
      exact eq ▸ hom_scale degR z v
    rw [left, hom_scale degP z (fun i => v i + b i), trans v, right, mul_add]

def bit (K : Type) [Field K] (b : Bool) : K := if b then 1 else 0

def allBits (b : Fin d → Bool) : Bool := decide (∀ i, b i = true)

theorem prod_bits (b : Fin d → Bool) :
    (∏ i, bit K (b i)) = bit K (allBits b) := by
  simp [bit, allBits, Finset.prod_ite_zero]

/-- A single coordinate projection of the extension field. -/
structure Projection (K : Type) [Field K] where
  send : K → Bool
  zero : send 0 = false
  one : send 1 = true
  additive : ∀ x y, send (x+y) = PIRPrivacy.bx (send x) (send y)

variable [Fintype K]

theorem projected_indicator (π : Projection K) (z : K) (gate hidden : Bool)
    (zeroGate : gate = true ↔ z = 0) :
    π.send (z^(Fintype.card K - 1) * bit K hidden) = ((!gate) && hidden) := by
  have pos := Nat.sub_pos_of_lt (Fintype.one_lt_card (α := K))
  cases gate with
  | true =>
    have eq := zeroGate.mp rfl
    rw [eq, zero_pow pos.ne', zero_mul, π.zero]
    rfl
  | false =>
    have nz : z ≠ 0 := fun e => Bool.false_ne_true (zeroGate.mpr e)
    rw [FiniteField.pow_card_sub_one_eq_one z nz, one_mul]
    cases hidden
    · exact π.zero
    · exact π.one

/-- The binary equality required by PIRPrivacy.Projected. -/
theorem projected_identity {P R : Poly K d}
    (degP : P.below (Fintype.card K - 1)) (degR : R.below (Fintype.card K - 1))
    (b : Fin d → Bool)
    (trans : ∀ X : Fin d → K, P.eval (fun i => X i + bit K (b i)) =
      (∏ i, bit K (b i)) + R.eval X)
    (π : Projection K) (z : K) (E : Fin d → K) (gate : Bool)
    (zeroGate : gate = true ↔ z = 0) :
    π.send (P.hom (Fintype.card K - 1) z (fun i => E i + z * bit K (b i))) =
      PIRPrivacy.bx ((!gate) && allBits b) (π.send (R.hom (Fintype.card K - 1) z E)) := by
  have pos := Nat.sub_pos_of_lt (Fintype.one_lt_card (α := K))
  rw [homogeneous_translation degP degR pos (fun i => bit K (b i)) _ trans,
      π.additive, prod_bits, projected_indicator π z gate (allBits b) zeroGate]

theorem folded_bit {P R : Poly K d}
    (degP : P.below (Fintype.card K - 1)) (degR : R.below (Fintype.card K - 1))
    (b : Fin d → Bool)
    (trans : ∀ X : Fin d → K, P.eval (fun i => X i + bit K (b i)) =
      (∏ i, bit K (b i)) + R.eval X)
    (π : Projection K) (z : K) (E : Fin d → K) (gate : Bool)
    (zeroGate : gate = true ↔ z = 0) :
    PIRPrivacy.bx
      (π.send (P.hom (Fintype.card K - 1) z (fun i => E i + z * bit K (b i))))
      (PIRPrivacy.bx (allBits b) (π.send (R.hom (Fintype.card K - 1) z E))) =
      (gate && allBits b) :=
  PIRPrivacy.projected_step _ _ _ _ (projected_identity degP degR b trans π z E gate zeroGate)


/-- A binary linear encoding of the coordinates in one block.
The map sending a bit string to its expansion in a field basis has these
properties.  We need only injectivity and preservation of XOR and zero. -/
structure Encoding (K : Type) [Field K] (k : Nat) where
  pack : (Fin k → Bool) → K
  zero : pack (fun _ => false) = 0
  injective : Function.Injective pack
  add : ∀ r s, pack (fun j => PIRPrivacy.bx (r j) (s j)) = pack r + pack s

variable {k : Nat}

omit [Fintype K] in
theorem gate_iff_zero (e : Encoding K k) (u : Fin k → Bool) :
    allBits u = true ↔ e.pack (fun j => !(u j)) = 0 := by
  rw [allBits, decide_eq_true_eq, ← e.zero]
  constructor
  · intro h
    apply congrArg e.pack
    funext j
    rw [h j]
    rfl
  · intro h j
    have hj : (!(u j)) = false := congrFun (e.injective h) j
    cases hu : u j <;> simp_all only [Bool.not_false, Bool.true_eq_false]

def word (u p : Fin k → Bool) (b : Bool) : Fin k → Bool :=
  fun j => PIRPrivacy.bx (p j) ((!u j) && b)

omit [Fintype K] in
theorem pack_word (e : Encoding K k) (u p : Fin k → Bool) (b : Bool) :
    e.pack (word u p b) = e.pack p + e.pack (fun j => !(u j)) * bit K b := by
  unfold word
  rw [e.add p (fun j => (!u j) && b)]
  cases b <;> simp [bit, e.zero]

/-- End-to-end equality for one row with the actual pad and word bits.
The only polynomial input is the unscaled shift identity and the degree bounds. -/
theorem fold_from_words {P R : Poly K d}
    (degP : P.below (Fintype.card K - 1)) (degR : R.below (Fintype.card K - 1))
    (b : Fin d → Bool)
    (trans : ∀ X : Fin d → K, P.eval (fun i => X i + bit K (b i)) =
      (∏ i, bit K (b i)) + R.eval X)
    (π : Projection K) (e : Encoding K k) (u : Fin k → Bool)
    (p : Fin d → Fin k → Bool) :
    let z := e.pack (fun j => !(u j))
    let Q := Fintype.card K - 1
    PIRPrivacy.bx
      (π.send (P.hom Q z (fun i => e.pack (word u (p i) (b i)))))
      (PIRPrivacy.bx (allBits b) (π.send (R.hom Q z (fun i => e.pack (p i))))) =
      (allBits u && allBits b) := by
  dsimp only
  simp only [pack_word]
  exact folded_bit degP degR b trans π _ (fun i => e.pack (p i)) _ (gate_iff_zero e u)

end PIRRow
