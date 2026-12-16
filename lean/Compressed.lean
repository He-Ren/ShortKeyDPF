import Tree
import Fingerprint
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Ring

/-!
A single end-to-end object: every input specifies the point, the payload and
all sampled roots. The additional field element is the initial fingerprint
draw. Neither the point nor any other party's private seed is given to Eval.
-/
noncomputable section
namespace Compressed
open NestedDPF NestedDPF.Tree
open scoped Classical

/-- d is the number of inner seed trees; m = d + 2. -/
abbrev Input (d κ n : ℕ) :=
  Root n × Bool × (Root κ × Root κ) × (Fin d → Root κ × Root κ)
abbrev Public (κ : ℕ) := Tree.Word κ × List (Tree.Word κ)
abbrev width (d κ n : ℕ) := n * (κ + 2) + 1 + d * (κ * (κ + 2) + 1)
abbrev source (d κ n : ℕ) := n + 1 + 2 * (d + 1) * κ

theorem input_card (d κ n : ℕ) :
    Fintype.card (Input d κ n) = 2 ^ source d κ n := by
  simp only [Input, Root, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, source]
  rw [← Nat.pow_add, ← Nat.pow_mul]
  conv_rhs => rw [show n + 1 + 2 * (d + 1) * κ = (n + 1) + ((κ + κ) + (κ + κ) * d) by ring]
  conv_rhs => rw [pow_add, pow_succ, pow_add]
  ac_rfl

variable {d κ n : ℕ} (G : Expand κ) (H : Root κ → Bool)
def generated (u : Input d κ n) : Public κ :=
  publicWords (tree n G H) (tree κ G H) u.1 u.2.1 u.2.2.1.1 u.2.2.1.2
    (List.ofFn u.2.2.2)

def privateKeys (u : Input d κ n) :=
  keys u.2.2.1.1 u.2.2.1.2 (List.ofFn u.2.2.2)

def packBits (d n : ℕ) (c : Public κ) : CW.Word (width d κ n) :=
  fun i => (packPublic c)[i.val]?.getD false

def asWord (u : Input d κ n) := packBits d n (generated G H u)

theorem packed_length (u : Input d κ n) :
    (packPublic (generated G H u)).length = width d κ n := by
  simpa [generated, width] using
    public_length (d+2) G H u.1 u.2.1 u.2.2.1.1 u.2.2.1.2 (List.ofFn u.2.2.2)
      (by simp)

theorem words_equal (u v : Input d κ n) (e : asWord G H u = asWord G H v) :
    generated G H u = generated G H v := by
  apply packPublic_inj G H _ _ _ _ _ _ _ _ _ _ (by simp)
  change packPublic (generated G H u) = packPublic (generated G H v)
  apply List.ext_getElem ((packed_length G H u).trans (packed_length G H v).symm)
  intro i hu hv
  have e' := congrFun e ⟨i, (packed_length G H u) ▸ hu⟩
  simpa only [asWord, packBits, List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hv,
    Option.getD_some] using e'

/-- Identical correction strings from different tapes contribute only once. -/
def support (d n : ℕ) : Finset (CW.Word (width d κ n)) :=
  (Finset.univ : Finset (Input d κ n)).image (asWord G H)

theorem in_support (u : Input d κ n) : asWord G H u ∈ support G H d n :=
  Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩

theorem support_card (d n : ℕ) : (support G H d n).card ≤ 2 ^ source d κ n := by
  unfold support
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, input_card]

/-- Enumerate tapes in a fixed public order and take the first match, if any. -/
def unpack (d n : ℕ) (w : CW.Word (width d κ n)) : Option (Public κ) :=
  ((Finset.univ : Finset (Input d κ n)).toList.find?
    (fun v => decide (asWord G H v = w))).map (generated G H)

theorem unpack_of_generated (u : Input d κ n) :
    unpack G H d n (asWord G H u) = some (generated G H u) := by
  unfold unpack
  cases eq : (Finset.univ : Finset (Input d κ n)).toList.find?
      (fun v => decide (asWord G H v = asWord G H u)) with
  | none =>
    have h := List.find?_eq_none.mp eq u (Finset.mem_toList.mpr (Finset.mem_univ _))
    exact (h (by simp)).elim
  | some v =>
    have hm := List.find?_some eq
    have e : asWord G H v = asWord G H u := of_decide_eq_true hm
    exact congrArg some (words_equal G H v u e)

variable {K : Type} [Field K] [Fintype K]

def common (u : Input d κ n) (z : K) :=
  CW.encode (support G H d n) (asWord G H u) z

def restore (d n : ℕ) (tag : K × K) : Option (Public κ) :=
  (CW.decode (support G H d n) tag).bind (unpack G H d n)

theorem recover_public (u : Input d κ n) {t : ℕ} (hk : 0 < κ)
    (ht : CW.exponent (source d κ n) κ (width d κ n) ≤ t)
    (hK : Fintype.card K = 2 ^ t) (z : K) :
    restore G H d n (common G H u z) = some (generated G H u) := by
  unfold restore common
  rw [CW.decode_encode (in_support G H u) hk (support_card G H d n) ht hK]
  exact unpack_of_generated G H u

/-- The index is a public role known from the channel and not payload bits. -/
abbrev Local (κ : ℕ) (K : Type) := Key (Root κ) × (K × K)

def gen (u : Input d κ n) (z : K) : List (Local κ K) :=
  (privateKeys u).map fun p => (p, common G H u z)

def run (d : ℕ) (x : Root n) (k : Local κ K) : Bool :=
  match restore G H d n k.2 with
  | none => false
  | some c => eval (finSpace (2^κ)) (tree n G H) (tree κ G H) c x () k.1

def reconstruct (d : ℕ) (x : Root n) (ks : List (Local κ K)) : Bool :=
  ks.foldr (fun k v => Bool.xor (run G H d x k) v) false

theorem perfect (u : Input d κ n) {t : ℕ} (hk : 0 < κ)
    (ht : CW.exponent (source d κ n) κ (width d κ n) ≤ t)
    (hK : Fintype.card K = 2 ^ t) (z : K) (x : Root n) :
    (gen G H u z).length = d + 2 ∧
    reconstruct G H d x (gen G H u z) = (if u.1 = x then u.2.1 else false) := by
  have h := nested_correct (d+2) (by omega) G H u.1 u.2.1 u.2.2.1.1 u.2.2.1.2
    (List.ofFn u.2.2.2) (by simp) x
  constructor
  · rw [gen, List.length_map]; exact h.1
  · have he : ∀ ks : List (Key (Root κ)),
        reconstruct G H d x (ks.map (fun p => (p, common G H u z))) =
          combine (eval (finSpace (2^κ)) (tree n G H) (tree κ G H)
            (generated G H u) x ()) ks := by
      intro ks
      induction ks with
      | nil => rfl
      | cons k ks ih =>
        simp only [reconstruct, List.map_cons, List.foldr_cons, combine_cons] at ih ⊢
        rw [ih]
        simp only [run, recover_public G H u hk ht hK z]
    exact (he (privateKeys u)).trans h.2

def wire {t : ℕ} (hK : Fintype.card K = 2 ^ t) (k : Local κ K) : List Bool :=
  let e := Fintype.equivFinOfCardEq hK
  Tree.bits k.1.seed ++ Tree.bits (e k.2.1) ++ Tree.bits (e k.2.2)

omit [Field K] in
theorem wire_length {t : ℕ} (hK : Fintype.card K = 2 ^ t) (k : Local κ K) :
    (wire hK k).length = κ + 2 * t := by
  simp only [wire, List.length_append, bits_length]
  omega

omit [Field K] in
theorem wire_faithful {t : ℕ} (hK : Fintype.card K = 2 ^ t) {a b : Local κ K}
    (role : a.1.index = b.1.index) (h : wire hK a = wire hK b) : a = b := by
  unfold wire at h
  obtain ⟨ab, et⟩ := List.append_inj h (by simp [bits_length])
  obtain ⟨es, ez⟩ := List.append_inj ab (by simp [bits_length])
  have hs := Tree.bits_inj.mp es
  have hz := (Fintype.equivFinOfCardEq hK).injective (Tree.bits_inj.mp ez)
  have hh := (Fintype.equivFinOfCardEq hK).injective (Tree.bits_inj.mp et)
  rcases a with ⟨⟨_, _⟩, _, _⟩
  rcases b with ⟨⟨_, _⟩, _, _⟩
  simp_all

end Compressed
