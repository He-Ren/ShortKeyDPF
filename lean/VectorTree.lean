import PRG

/-!
The vector leaf variant. The same k-bit PRG is sampled with a long output.
At internal nodes only its two child blocks are used. At leaves we use only
the final B bits. This permits a single hybrid over q+1 positions.
-/
noncomputable section
namespace VectorTree
open NestedDPF NestedDPF.Tree TreePRG
variable {κ B q : ℕ}
abbrev Payload (B : ℕ) := Fin B → Bool
abbrev Sample (κ B : ℕ) := Block κ × Payload B
abbrev Long (κ B : ℕ) := Root κ → Sample κ B
variable (P : Long κ B)
def branch : Expand κ := fun r => (P r).1
structure CW (κ B : ℕ) where
  cs : List (Correction κ)
  w : Payload B
def consCW (c : Correction κ) (w : CW κ B) : CW κ B := ⟨c::w.cs, w.w⟩
def terminal (b x y : Payload B) : Payload B := fun i => (b i ^^ x i) ^^ y i
def gen (b : Payload B) : List Bool → Node κ → Node κ → CW κ B
 | [], l, r => ⟨[], terminal b (P l.seed).2 (P r.seed).2⟩
 | a::xs,l,r =>
   let c := correction (branch P) l r a
   consCW c (gen b xs (follow (branch P) c l a) (follow (branch P) c r a))

def coord (w : CW κ B) (i : Fin B) : Tree.Word κ := ⟨w.cs, w.w i⟩
def eval (w : CW κ B) (x : Root q) (s : Node κ) : Payload B :=
  fun i => evalPath (branch P) (fun r => (P r).2 i) (coord w i) (bits x) s
theorem project (b : Payload B) (x : List Bool) (l r : Node κ) (i : Fin B) :
   coord (gen P b x l r) i =
   generate (branch P) (fun s => (P s).2 i) (b i) x l r := by
  induction x generalizing l r with
  | nil => rfl
  | cons a xs ih =>
    rw [gen, generate, ← ih]
    rfl
theorem correct (b : Payload B) (a x : Root q) (l r : Root κ) :
    let L : Node κ := ⟨l,false⟩
    let R : Node κ := ⟨r,true⟩
    let w := gen P b (bits a) L R
    (fun i => eval P w x L i ^^ eval P w x R i) =
      if a = x then b else fun _ => false := by
  intro L R w
  funext i
  unfold eval w
  rw [project, paths_correct _ _ _ _ _ _ _ (by rfl)]
  by_cases h : a = x <;> simp [point, bits_inj, h]
def serialize (w : CW κ B) (s : Root κ) : List Bool :=
  bits s ++ w.cs.flatMap packStep ++ List.ofFn w.w
theorem wire (b : Payload B) (a : Root q) (l r : Node κ) (s : Root κ) :
    (serialize (gen P b (bits a) l r) s).length = κ + q * (κ+2) + B := by
  have depth (xs : List Bool) (u v : Node κ) :
      ((gen P b xs u v).cs.flatMap packStep).length = xs.length * (κ+2) := by
    induction xs generalizing u v with
    | nil => simp [gen]
    | cons a xs ih => simp [gen,consCW,ih,Nat.succ_mul,add_comm]
  simp [serialize,depth,add_assoc]

theorem swap (b : Payload B) (x : List Bool) (l r : Node κ) :
    gen P b x l r = gen P b x r l := by
  induction x generalizing l r with
  | nil =>
    have e : terminal b (P l.seed).2 (P r.seed).2 = terminal b (P r.seed).2 (P l.seed).2 := by
      funext i
      simp only [terminal, Bool.xor_assoc]
      rw [Bool.xor_comm ((P l.seed).2 i)]
    simp [gen, e]
  | cons a xs ih => rw [gen, gen, correction_swap (branch P) l r a, ih]

theorem step (b : Payload B) (a : Bool) (xs : List Bool) (l : Node κ) (r : Root κ) :
    gen P b (a::xs) l ⟨r,!l.ctrl⟩ =
    let p := split (branch P) l a (branch P r)
    let u := follow (branch P) p.1 l a
    consCW p.1 (gen P b xs u ⟨p.2,!u.ctrl⟩) := by
  let c := correction (branch P) l ⟨r, !l.ctrl⟩ a
  let u := follow (branch P) c l a
  have active : (l.ctrl ^^ (!l.ctrl)) = true := by cases l.ctrl <;> rfl
  have h := keep_active (branch P) l ⟨r,!l.ctrl⟩ a active
  have h' : follow (branch P) c ⟨r,!l.ctrl⟩ a =
      ⟨(split (branch P) l a (branch P r)).2, !u.ctrl⟩ := by
    have eq {i j : Bool} (t : (i ^^ j) = true) : j = !i := by cases i <;> cases j <;> simp_all
    exact congrArg (Node.mk _) (eq h)
  change consCW c (gen P b xs u (follow (branch P) c ⟨r,!l.ctrl⟩ a)) = _
  rw [h']
  rfl

def perm (b x : Payload B) : Payload B ≃ Payload B where
  toFun := terminal b x
  invFun := terminal b x
  left_inv y := by funext i; unfold terminal; rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  right_inv y := by funext i; unfold terminal; rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
end VectorTree
