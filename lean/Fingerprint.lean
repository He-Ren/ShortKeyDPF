import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
Polynomial fingerprints of public bit strings. Counts use exact naturals,
so the probability statement is independent of a floating-point model.
The chosen fallback need only be deterministic on finite nonempty sets.
-/
noncomputable section
namespace CW
open Polynomial
open scoped Classical

abbrev Word (T : ℕ) := Fin T → Bool
variable {T : ℕ}

def poly (K : Type) [Field K] (w : Word T) : K[X] :=
  ∑ i : Fin T, monomial i.val (if w i then 1 else 0)

theorem coeff_poly (K : Type) [Field K] (w : Word T) (i : Fin T) :
    (poly K w).coeff i.val = if w i then 1 else 0 := by
  unfold poly
  rw [finset_sum_coeff, Finset.sum_eq_single i]
  · simp [coeff_monomial]
  · intro j _ hji
    simp [coeff_monomial, show j.val ≠ i.val from fun e => hji (Fin.ext e)]
  · simp

theorem poly_injective (K : Type) [Field K] :
    Function.Injective (poly (T := T) K) := by
  intro a b h
  funext i
  have e := congrArg (fun p : K[X] => p.coeff i.val) h
  change (poly K a).coeff i.val = (poly K b).coeff i.val at e
  rw [coeff_poly, coeff_poly] at e
  cases ha : a i <;> cases hb : b i <;> simp_all

theorem degree (K : Type) [Field K] (w : Word T) :
    (poly K w).natDegree ≤ T - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (by omega)

variable {K : Type} [Field K]

def hash (w : Word T) (z : K) := (poly K w).eval z

def bad (K : Type) [Field K] (s : Finset (Word T)) (w : Word T) : Finset K :=
  (s.erase w).biUnion fun v => (poly K v - poly K w).roots.toFinset

theorem mem_bad {s : Finset (Word T)} {w : Word T} {z : K} :
    z ∈ bad K s w ↔ ∃ v ∈ s, v ≠ w ∧ hash v z = hash w z := by
  simp only [bad, Finset.mem_biUnion, Finset.mem_erase, Multiset.mem_toFinset,
    Polynomial.mem_roots', Polynomial.IsRoot.def, eval_sub, sub_eq_zero, ne_eq,
    (poly_injective K).eq_iff, hash]
  constructor
  · rintro ⟨v, ⟨hne, hv⟩, _, he⟩
    exact ⟨v, hv, hne, he⟩
  · rintro ⟨v, hv, hne, he⟩
    exact ⟨v, ⟨hne, hv⟩, hne, he⟩

/-- The union bound is over different words, not different random tapes. -/
theorem bad_card (K : Type) [Field K] {s : Finset (Word T)} {w : Word T}
    (hw : w ∈ s) : (bad K s w).card ≤ (s.card - 1) * (T - 1) := by
  rw [← Finset.card_erase_of_mem hw]
  apply Finset.card_biUnion_le_card_mul
  intro v _
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    ((natDegree_sub_le _ _).trans (max_le (degree K v) (degree K w))))

/-- The exponent specified in the manuscript, without optional upward rounding. -/
def exponent (sBits κ T : ℕ) := sBits + κ + Nat.clog 2 (T + 1)

variable [Fintype K]

theorem bad_scaled {s : Finset (Word T)} {w : Word T} (hw : w ∈ s)
    {sBits κ t : ℕ} (hs : s.card ≤ 2 ^ sBits)
    (ht : exponent sBits κ T ≤ t) (hK : Fintype.card K = 2 ^ t) :
    (bad K s w).card * 2 ^ κ ≤ Fintype.card K := by
  calc
    _ ≤ (2 ^ sBits * (T + 1)) * 2 ^ κ := Nat.mul_le_mul_right _
      ((bad_card K hw).trans (Nat.mul_le_mul (by omega) (by omega)))
    _ ≤ (2 ^ sBits * 2 ^ Nat.clog 2 (T + 1)) * 2 ^ κ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) (T+1)))
    _ = 2 ^ exponent sBits κ T := by
      unfold exponent
      rw [pow_add, pow_add, mul_right_comm]
    _ ≤ Fintype.card K := hK.symm ▸ Nat.pow_le_pow_right (by decide) ht

theorem good_exists {s : Finset (Word T)} {w : Word T} {κ : ℕ} (hk : 0 < κ)
    (small : (bad K s w).card * 2 ^ κ ≤ Fintype.card K) :
    ∃ z : K, z ∉ bad K s w := by
  have ht : 2 ≤ 2 ^ κ := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hh := (Nat.mul_le_mul_left (bad K s w).card ht).trans small
  have hp : 0 < Fintype.card K := Fintype.card_pos
  have hl : (bad K s w).card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_not_mem_of_card_lt_card hl
  exact ⟨z,hz⟩

/-- The first draw is kept unless it collides. In that case search the good points. -/
def repair (s : Finset (Word T)) (w : Word T) (z : K) : K :=
  if z ∈ bad K s w then (Finset.univ \ bad K s w).toList.headD z else z

theorem repair_good {s : Finset (Word T)} {w : Word T}
    (hex : ∃ v : K, v ∉ bad K s w) (z : K) :
    repair s w z ∉ bad K s w := by
  unfold repair
  split
  · obtain ⟨v, hv⟩ := hex
    let good := (Finset.univ \ bad K s w : Finset K)
    have hv' : v ∈ good.toList :=
      Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)
    have hh : good.toList.headD z ∈ good.toList := by
      cases h : good.toList with
      | nil => simp [h] at hv'
      | cons a l => simp
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hh)).2
  · assumption

def raw (w : Word T) (z : K) := (z, hash w z)
def encode (s : Finset (Word T)) (w : Word T) (z : K) := raw w (repair s w z)

def decode (s : Finset (Word T)) (p : K × K) : Option (Word T) :=
  (s.filter (fun v => hash v p.1 = p.2)).toList.head?

theorem recover {s : Finset (Word T)} {w : Word T} (hw : w ∈ s)
    (hex : ∃ v : K, v ∉ bad K s w) (z : K) : decode s (encode s w z) = some w := by
  let u := repair s w z
  have hu : u ∉ bad K s w := repair_good hex z
  have e : s.filter (fun v => hash v u = hash w u) = {w} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.mem_filter.mpr ⟨hw,rfl⟩, ?_⟩
    intro v hv
    obtain ⟨hvs, he⟩ := Finset.mem_filter.mp hv
    by_contra h
    exact hu (mem_bad.mpr ⟨v,hvs,h,he⟩)
  change (s.filter (fun v => hash v u = hash w u)).toList.head? = some w
  rw [e, Finset.toList_singleton]
  rfl

theorem decode_encode {s : Finset (Word T)} {w : Word T} (hw : w ∈ s)
    {sBits κ t : ℕ} (hk : 0 < κ) (hs : s.card ≤ 2 ^ sBits)
    (ht : exponent sBits κ T ≤ t) (hK : Fintype.card K = 2 ^ t) (z : K) :
    decode s (encode s w z) = some w :=
  recover hw (good_exists hk (bad_scaled hw hs ht hK)) z

end CW
