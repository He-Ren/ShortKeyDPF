import EdgeFinal

/-!
A bit-level parser for the directed-edge compiler. The public parameters fix
all lengths, and parties recover their local keys from a single bit string.
The inverse property below is proved for every choice of client coins.
-/
namespace EdgeWire
open NestedDPF NestedDPF.Tree VectorTree EdgeVector EdgeFinal LiftPIR
variable {κ B q : ℕ} {I J Q : Type}

def readSeed (κ : ℕ) (l : List Bool) : Root κ :=
  ((BitVec.ofBoolListLE l.reverse).setWidth κ).toFin

theorem readSeed_bits (s : Root κ) : readSeed κ (bits s) = s := by
  have eq : (BitVec.ofBoolListLE (bits s).reverse).setWidth κ = BitVec.ofFin s := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsb_ofBoolListLE]
    simp [bits, hi, List.getD, List.getElem?_ofFn]
  exact congrArg BitVec.toFin eq

theorem take {l : List Bool} {n : ℕ} (h : l.length = n) (r : List Bool) :
    (l ++ r).take n = l := by simp [← h]
theorem drop {l : List Bool} {n : ℕ} (h : l.length = n) (r : List Bool) :
    (l ++ r).drop n = r := by simp [← h]

def readStep (κ : ℕ) (l : List Bool) : Correction κ :=
  ⟨readSeed κ (l.take κ), fun d => (l.drop κ).getD (if d then 1 else 0) false⟩

theorem readStep_pack (c : Correction κ) : readStep κ (packStep c) = c := by
  unfold readStep packStep
  rw [take (bits_length _), drop (bits_length _), readSeed_bits]
  have hf : (fun d : Bool => [c.flip false, c.flip true].getD (if d then 1 else 0) false) =
      c.flip := by funext d; cases d <;> rfl
  rw [hf]

def readCW (κ B : ℕ) : ℕ → List Bool → CW κ B × List Bool
  | 0, l => (⟨[], fun i => l.getD i.val false⟩, l.drop B)
  | q + 1, l =>
    let a := readStep κ (l.take (κ + 2))
    let t := readCW κ B q (l.drop (κ + 2))
    (consCW a t.1, t.2)

theorem readCW_pack (cs : List (Correction κ)) (w : Payload B) (tail : List Bool) :
    readCW κ B cs.length (cs.flatMap packStep ++ List.ofFn w ++ tail) =
      (⟨cs, w⟩, tail) := by
  induction cs with
  | nil =>
    simp only [List.length_nil, List.flatMap_nil, List.nil_append, readCW,
      drop List.length_ofFn]
    have eq : (fun i : Fin B => (List.ofFn w ++ tail).getD i.val false) = w := by
      funext i
      have hi : i.val < (List.ofFn w).length := by simp
      simp [List.getD, List.getElem?_append_left hi, List.getElem?_ofFn]
    rw [eq]
  | cons c cs ih =>
    rw [List.length_cons, readCW, List.flatMap_cons, List.append_assoc, List.append_assoc,
      take (packStep_length _), drop (packStep_length _), readStep_pack, ← List.append_assoc, ih]
    rfl

def readKey (κ B q : ℕ) (l : List Bool) : Key κ B × List Bool :=
  let t := readCW κ B q (l.drop κ)
  ((readSeed κ (l.take κ), t.1), t.2)

theorem readKey_pack (k : Key κ B) (h : k.2.cs.length = q) (tail : List Bool) :
    readKey κ B q (EdgeVector.wire k ++ tail) = (k,tail) := by
  rw [← h]
  unfold readKey EdgeVector.wire serialize
  rw [List.append_assoc, List.append_assoc, take (bits_length _), drop (bits_length _),
    readSeed_bits, ← List.append_assoc, readCW_pack]

variable [DecidableEq I]

def readLocal (κ B q : ℕ) : List I → List Bool → Edge.Local I (Key κ B)
  | [], _ => fun _ => none
  | i :: is, l =>
    let left := readKey κ B q l
    let right := readKey κ B q left.2
    let rest := readLocal κ B q is right.2
    fun j => if j = i then some (left.1, right.1) else rest j

theorem readLocal_pack (ks : I → Key κ B × Key κ B)
    (h : ∀ i, (ks i).1.2.cs.length = q ∧ (ks i).2.2.cs.length = q)
    (is : List I) (j : I) :
    readLocal κ B q is
      (is.flatMap fun i => EdgeVector.wire (ks i).1 ++ EdgeVector.wire (ks i).2) j =
      if j ∈ is then some (ks j) else none := by
  induction is with
  | nil => simp [readLocal]
  | cons i is ih =>
    rw [List.flatMap_cons, List.append_assoc, readLocal, readKey_pack _ (h i).1]
    dsimp only
    rw [readKey_pack _ (h i).2]
    by_cases hij : j = i
    · subst j; simp
    · simp [hij, ih]

variable [Fintype I] (G : Long κ B) (c : Q ≃ Root q) (e : J ≃ Fin B)

noncomputable def parse (κ B q : ℕ) (i : I) (l : List Bool) : Edge.Local I (Key κ B) :=
  readLocal κ B q (Finset.univ.erase i).toList l

theorem parse_send (i : I) (msg : I × I → Q × (J → Bit))
    (r : Edge.Coins I (EdgeVector.Coins κ)) :
    let ks := Edge.generate (DPF G c e) msg r
    parse κ B q i (send i ks) = Edge.distribute ks i := by
  intro ks
  have depth (b : Payload B) (xs : List Bool) (l r : Node κ) :
      (gen G b xs l r).cs.length = xs.length := by
    induction xs generalizing l r with
    | nil => rfl
    | cons a xs ih => simp [gen, consCW, ih]
  let k := fun j => ((ks (i,j)).1, (ks (j,i)).2)
  have ok (j : I) : (k j).1.2.cs.length = q ∧ (k j).2.2.cs.length = q := by
    simp [k, ks, Edge.generate, DPF, EdgeVector.keys, depth]
  funext j
  simpa [parse, send, k, Edge.distribute, ite_not] using
    readLocal_pack k ok (Finset.univ.erase i).toList j

/-- The wire image of the coalition, computed solely from its visible endpoints. -/
noncomputable def view (h : I) (v : Edge.View I (Key κ B)) : I → Option (List Bool) :=
  fun i => if i = h then none else
    some ((Finset.univ.erase i).toList.flatMap fun j =>
      match Edge.readOut i v j with
      | some (l,r) => EdgeVector.wire l ++ EdgeVector.wire r
      | none => [])

theorem view_observe (h : I) (ks : Edge.PairKeys I (Key κ B)) :
    view h (Edge.observe h ks) = fun i => if i = h then none else some (send i ks) := by
  funext i
  by_cases hi : i = h
  · simp [view, hi]
  simp only [view, if_neg hi, Edge.readOut_observe h ks i hi, send]
  apply congrArg some
  suffices ∀ (is : List I), i ∉ is →
      (is.flatMap fun j =>
        match Edge.distribute ks i j with
        | some (l,r) => EdgeVector.wire l ++ EdgeVector.wire r
        | none => []) =
      is.flatMap fun j => EdgeVector.wire (ks (i,j)).1 ++ EdgeVector.wire (ks (j,i)).2 from
    this _ (by simp)
  intro is
  induction is with
  | nil => simp
  | cons j js ih =>
    intro hj
    simp only [List.mem_cons, not_or] at hj
    rw [List.flatMap_cons, List.flatMap_cons, ih hj.2]
    simp [Edge.distribute, Ne.symm hj.1]

end EdgeWire
