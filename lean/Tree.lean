import Nested

/-!
A binary two-party DPF for use in the nested-root construction.

An expansion G returns two child states, each consisting of a κ-bit seed
and a control bit. H converts a leaf seed to one bit. Both are arbitrary
deterministic functions here. Only reconstruction and encoding size are
proved, not pseudorandomness, computational privacy, or efficiency.
-/

namespace NestedDPF.Tree

variable {κ n : Nat}

/-- A root or an address, most significant bit first. -/
def bits (s : Root n) : List Bool :=
  (List.ofFn fun i : Fin n => (BitVec.ofFin s).getLsbD i.val).reverse

@[simp] theorem bits_length (s : Root n) : (bits s).length = n := by
  simp [bits]

theorem bits_inj {x y : Root n} : bits x = bits y ↔ x = y := by
  constructor
  · intro h
    have eq := List.reverse_inj.mp h
    have hb : BitVec.ofFin x = BitVec.ofFin y := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have e := congrArg (fun l : List Bool => l[i]?) eq
      simpa [List.getElem?_ofFn, hi] using e
    exact congrArg BitVec.toFin hb
  · intro h
    rw [h]

def seedXor (x y : Root κ) : Root κ :=
  (BitVec.ofFin x ^^^ BitVec.ofFin y).toFin

private theorem cancel_left (x y : Root κ) : seedXor x (seedXor x y) = y := by
  have h : BitVec.ofFin x ^^^ (BitVec.ofFin x ^^^ BitVec.ofFin y) = BitVec.ofFin y := by
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  exact congrArg BitVec.toFin h

private theorem cancel_right (x y : Root κ) : seedXor y (seedXor x y) = x := by
  rw [show seedXor x y = seedXor y x from
      congrArg BitVec.toFin (BitVec.xor_comm (BitVec.ofFin x) (BitVec.ofFin y))]
  exact cancel_left y x

structure Node (κ : Nat) where
  seed : Root κ
  ctrl : Bool

abbrev Expand (κ : Nat) := Root κ → Bool → Node κ

/-- One seed correction and a separate correction bit for each branch. -/
structure Correction (κ : Nat) where
  delta : Root κ
  flip : Bool → Bool

structure Word (κ : Nat) where
  levels : List (Correction κ)
  last : Bool

def correction (G : Expand κ) (l r : Node κ) (keep : Bool) : Correction κ where
  delta := seedXor (G l.seed (!keep)).seed (G r.seed (!keep)).seed
  flip d := ((G l.seed d).ctrl ^^ (G r.seed d).ctrl) ^^ (d == keep)

/-- Both roles use the same step. The parent control bit gates both changes. -/
def follow (G : Expand κ) (c : Correction κ) (s : Node κ) (d : Bool) : Node κ :=
  let t := G s.seed d
  ⟨if s.ctrl then seedXor t.seed c.delta else t.seed,
   t.ctrl ^^ (s.ctrl && c.flip d)⟩

private theorem ctrl_equation (a b x y v : Bool) (h : (a ^^ b) = true) :
    ((x ^^ (a && ((x ^^ y) ^^ v))) ^^ (y ^^ (b && ((x ^^ y) ^^ v)))) = v := by
  cases a <;> cases b <;> cases x <;> cases y <;> cases v <;> simp_all

/-- A pair that was active keeps complementary controls only on the target branch. -/
theorem controls (G : Expand κ) (l r : Node κ) (keep d : Bool)
    (h : (l.ctrl ^^ r.ctrl) = true) :
    ((follow G (correction G l r keep) l d).ctrl ^^
     (follow G (correction G l r keep) r d).ctrl) = (d == keep) :=
  ctrl_equation l.ctrl r.ctrl (G l.seed d).ctrl (G r.seed d).ctrl (d == keep) h

theorem keep_active (G : Expand κ) (l r : Node κ) (keep : Bool)
    (h : (l.ctrl ^^ r.ctrl) = true) :
    ((follow G (correction G l r keep) l keep).ctrl ^^
     (follow G (correction G l r keep) r keep).ctrl) = true := by
  rw [controls G l r keep keep h]
  simp

private theorem seeds_equal (a b : Bool) (x y : Root κ) (h : (a ^^ b) = true) :
    (if a then seedXor x (seedXor x y) else x) =
      (if b then seedXor y (seedXor x y) else y) := by
  cases a <;> cases b <;> simp_all [cancel_left, cancel_right]

private theorem ctrl_equal {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem node_eq {a b : Node κ} (hs : a.seed = b.seed)
    (hc : a.ctrl = b.ctrl) : a = b := by
  cases a
  cases b
  simp_all

/-- At the first differing address bit both states coincide exactly. -/
theorem lose_equal (G : Expand κ) (l r : Node κ) (keep d : Bool)
    (h : (l.ctrl ^^ r.ctrl) = true) (ne : d ≠ keep) :
    follow G (correction G l r keep) l d =
      follow G (correction G l r keep) r d := by
  apply node_eq
  · rw [Bool.eq_not_of_ne ne]
    exact seeds_equal l.ctrl r.ctrl (G l.seed (!keep)).seed (G r.seed (!keep)).seed h
  · apply ctrl_equal
    rw [controls G l r keep d h]
    simp [ne]

def push (c : Correction κ) (w : Word κ) : Word κ :=
  ⟨c :: w.levels, w.last⟩

/-- Key generation traverses the distinguished path only. -/
def generate (G : Expand κ) (H : Root κ → Bool) (b : Bool) :
    List Bool → Node κ → Node κ → Word κ
  | [], l, r => ⟨[], (b ^^ H l.seed) ^^ H r.seed⟩
  | keep :: ks, l, r =>
    let c := correction G l r keep
    push c (generate G H b ks (follow G c l keep) (follow G c r keep))

/-- Evaluation is total. Mismatched depths give a zero answer. -/
def evalPath (G : Expand κ) (H : Root κ → Bool) :
    Word κ → List Bool → Node κ → Bool
  | ⟨[], last⟩, [], s => H s.seed ^^ (s.ctrl && last)
  | ⟨c :: cs, last⟩, d :: ds, s =>
    evalPath G H ⟨cs, last⟩ ds (follow G c s d)
  | _, _, _ => false

private theorem eval_push (G : Expand κ) (H : Root κ → Bool)
    (c : Correction κ) (w : Word κ) (d : Bool) (ds : List Bool) (s : Node κ) :
    evalPath G H (push c w) (d :: ds) s = evalPath G H w ds (follow G c s d) := by
  cases w
  rfl

private theorem final_bit (a b x y payload : Bool) (h : (a ^^ b) = true) :
    ((x ^^ (a && ((payload ^^ x) ^^ y))) ^^
     (y ^^ (b && ((payload ^^ x) ^^ y)))) = payload := by
  cases a <;> cases b <;> cases x <;> cases y <;> cases payload <;> simp_all

/-- Reconstruction on all address lists and all starting nodes with opposite controls. -/
theorem paths_correct (G : Expand κ) (H : Root κ → Bool) (b : Bool)
    (a x : List Bool) (l r : Node κ) (h : (l.ctrl ^^ r.ctrl) = true) :
    (evalPath G H (generate G H b a l r) x l ^^
     evalPath G H (generate G H b a l r) x r) = point a b x := by
  induction a generalizing x l r with
  | nil =>
    cases x with
    | nil =>
      rw [point, if_pos rfl]
      exact final_bit l.ctrl r.ctrl (H l.seed) (H r.seed) b h
    | cons d ds => simp [generate, evalPath, point]
  | cons k ks ih =>
    cases x with
    | nil => simp [generate, push, evalPath, point]
    | cons d ds =>
      rw [generate, eval_push, eval_push]
      by_cases e : d = k
      · subst d
        rw [ih ds _ _ (keep_active G l r k h)]
        simp [point]
      · rw [lose_equal G l r k d h e, Bool.xor_self]
        simp [point, Ne.symm e]

/-- The same implementation gives the outer instance at depth n and
    the inner instance at depth κ. -/
def tree (n : Nat) (G : Expand κ) (H : Root κ → Bool) :
    BinaryDPF (Root n) (Root κ) (Word κ) where
  word a b l r := generate G H b (bits a) ⟨l, false⟩ ⟨r, true⟩
  left w l x _ := evalPath G H w (bits x) ⟨l, false⟩
  right w r x _ := evalPath G H w (bits x) ⟨r, true⟩
  correct a b l r x _ := by
    have h := paths_correct G H b (bits a) (bits x) ⟨l, false⟩ ⟨r, true⟩ rfl
    simpa only [point, bits_inj] using h

/-- Concrete instantiation of the arbitrary-party construction. -/
theorem nested_correct (m : Nat) (hm : 2 ≤ m) (G : Expand κ) (H : Root κ → Bool)
    (a : Root n) (b : Bool) (l r : Root κ) (tape : List (Root κ × Root κ))
    (ht : tape.length = m - 2) (x : Root n) :
    (keys l r tape).length = m ∧
    combine (eval (finSpace (2 ^ κ)) (tree n G H) (tree κ G H)
      (publicWords (tree n G H) (tree κ G H) a b l r tape) x ()) (keys l r tape) =
        if a = x then b else false :=
  correct_bits m κ hm (tree n G H) (tree κ G H) a b l r tape ht x

/-! The wire representation uses a fixed depth known from the domain.
    No lengths, party identifiers, or other roots are part of the common string. -/

def packStep (c : Correction κ) : List Bool :=
  bits c.delta ++ [c.flip false, c.flip true]

@[simp] theorem packStep_length (c : Correction κ) : (packStep c).length = κ + 2 := by
  simp [packStep]

theorem packStep_inj {c d : Correction κ} (h : packStep c = packStep d) : c = d := by
  unfold packStep at h
  obtain ⟨hs, ht⟩ := List.append_inj h (by simp)
  have delta : c.delta = d.delta := bits_inj.mp hs
  have flip : c.flip = d.flip := by
    funext b
    cases b
    · exact (List.cons.inj ht).1
    · exact (List.cons.inj (List.cons.inj ht).2).1
  cases c
  cases d
  simp_all

def packLevels : List (Correction κ) → Bool → List Bool
  | [], last => [last]
  | c :: cs, last => packStep c ++ packLevels cs last

theorem packLevels_length (cs : List (Correction κ)) (last : Bool) :
    (packLevels cs last).length = cs.length * (κ + 2) + 1 := by
  induction cs with
  | nil => simp [packLevels]
  | cons c cs ih =>
    simp only [packLevels, List.length_append, packStep_length, ih,
      List.length_cons, Nat.succ_mul]
    ac_rfl

private theorem pack_ne (d : Correction κ) (ds : List (Correction κ)) (a b : Bool) :
    packLevels (κ := κ) [] a ≠ packLevels (d :: ds) b := by
  intro h
  have hl : 2 ≤ (packLevels (d :: ds) b).length := by
    rw [packLevels, List.length_append, packStep_length]
    exact Nat.le_trans (Nat.le_add_left 2 κ) (Nat.le_add_right _ _)
  rw [← h] at hl
  exact Nat.not_succ_le_self 1 hl

private theorem packLevels_inj (cs ds : List (Correction κ)) (a b : Bool)
    (h : packLevels cs a = packLevels ds b) : cs = ds ∧ a = b := by
  induction cs generalizing ds with
  | nil =>
    cases ds with
    | nil => simpa [packLevels] using h
    | cons d ds =>
      exact False.elim (pack_ne d ds a b h)
  | cons c cs ih =>
    cases ds with
    | nil =>
      exact False.elim (pack_ne c cs b a h.symm)
    | cons d ds =>
      rw [packLevels, packLevels] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
      obtain ⟨h3, h4⟩ := ih ds h2
      rw [packStep_inj h1, h3, h4]
      exact ⟨rfl, rfl⟩

def pack (w : Word κ) : List Bool := packLevels w.levels w.last

theorem pack_inj {v w : Word κ} (h : pack v = pack w) : v = w := by
  obtain ⟨cs, a⟩ := v
  obtain ⟨ds, b⟩ := w
  obtain ⟨eq, eq'⟩ := packLevels_inj cs ds a b h
  rw [eq, eq']

theorem generate_depth (G : Expand κ) (H : Root κ → Bool) (b : Bool)
    (a : List Bool) (l r : Node κ) :
    (generate G H b a l r).levels.length = a.length := by
  induction a generalizing l r with
  | nil => rfl
  | cons k ks ih => simp [generate, push, ih]

@[simp] theorem word_length (G : Expand κ) (H : Root κ → Bool)
    (a : Root n) (b : Bool) (l r : Root κ) :
    (pack ((tree n G H).word a b l r)).length = n * (κ + 2) + 1 := by
  simp only [pack, tree, packLevels_length, generate_depth, bits_length]

def packTail : List (Word κ) → List Bool
  | [] => []
  | w :: ws => pack w ++ packTail ws

def packPublic (cw : Word κ × List (Word κ)) : List Bool :=
  pack cw.1 ++ packTail cw.2

theorem tail_length (G : Expand κ) (H : Root κ → Bool)
    (r : Root κ) (tape : List (Root κ × Root κ)) :
    (packTail (tailWords (tree κ G H) r tape)).length =
      tape.length * (κ * (κ + 2) + 1) := by
  induction tape generalizing r with
  | nil => simp [tailWords, packTail]
  | cons roots tape ih =>
    obtain ⟨l', r'⟩ := roots
    rw [tailWords, packTail, List.length_append, word_length, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem packTail_inj (G : Expand κ) (H : Root κ → Bool) (r s : Root κ)
    (t u : List (Root κ × Root κ)) (hl : t.length = u.length)
    (he : packTail (tailWords (tree κ G H) r t) =
      packTail (tailWords (tree κ G H) s u)) :
    tailWords (tree κ G H) r t = tailWords (tree κ G H) s u := by
  induction t generalizing r s u with
  | nil =>
    cases u with
    | nil => rfl
    | cons p ps => exact False.elim (Nat.succ_ne_zero ps.length hl.symm)
  | cons pair t ih =>
    obtain ⟨l₁, r₁⟩ := pair
    cases u with
    | nil => exact False.elim (Nat.succ_ne_zero t.length hl)
    | cons pair' u =>
      obtain ⟨l₂, r₂⟩ := pair'
      simp only [tailWords, packTail] at he
      obtain ⟨first, rest⟩ := List.append_inj he (by simp only [word_length])
      have tail := ih r₁ r₂ u (Nat.succ.inj hl) rest
      rw [tailWords, tailWords, pack_inj first, tail]

/-- For fixed public parameters the bit string uniquely identifies the
    correction words. The generator's inputs need not be unique. -/
theorem packPublic_inj (G : Expand κ) (H : Root κ → Bool)
    (a a' : Root n) (b b' : Bool) (l r l' r' : Root κ)
    (t u : List (Root κ × Root κ)) (hl : t.length = u.length)
    (he : packPublic (publicWords (tree n G H) (tree κ G H) a b l r t) =
      packPublic (publicWords (tree n G H) (tree κ G H) a' b' l' r' u)) :
    publicWords (tree n G H) (tree κ G H) a b l r t =
      publicWords (tree n G H) (tree κ G H) a' b' l' r' u := by
  simp only [packPublic, publicWords] at he
  obtain ⟨first, rest⟩ := List.append_inj he (by simp only [word_length])
  unfold publicWords
  rw [pack_inj first, packTail_inj G H r r' t u hl rest]

/-- Common bits for the outer tree and the m−2 seed trees. -/
theorem public_length (m : Nat) (G : Expand κ) (H : Root κ → Bool)
    (a : Root n) (b : Bool) (l r : Root κ)
    (tape : List (Root κ × Root κ)) (ht : tape.length = m - 2) :
    (packPublic (publicWords (tree n G H) (tree κ G H) a b l r tape)).length =
      n * (κ + 2) + 1 + (m - 2) * (κ * (κ + 2) + 1) := by
  simp only [packPublic, publicWords, List.length_append, word_length, tail_length, ht]

/-- Add one private root when the party's role is fixed externally. -/
theorem key_length (m : Nat) (G : Expand κ) (H : Root κ → Bool)
    (a : Root n) (b : Bool) (l r : Root κ)
    (tape : List (Root κ × Root κ)) (ht : tape.length = m - 2)
    (key : Key (Root κ)) :
    (bits key.seed ++
      packPublic (publicWords (tree n G H) (tree κ G H) a b l r tape)).length =
      κ + (n * (κ + 2) + 1 + (m - 2) * (κ * (κ + 2) + 1)) := by
  rw [List.length_append, bits_length, public_length m G H a b l r tape ht]

end NestedDPF.Tree
