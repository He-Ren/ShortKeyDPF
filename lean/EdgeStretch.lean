import EdgeResult

/-!
One possible instantiation of the long expander with the ordinary
two-child expander. At each of R rounds retain one seed, emit κ+2 bits,
and finish with one complete generator block. The concrete loss is R+1.
-/
noncomputable section
namespace EdgeStretch
open NestedDPF NestedDPF.Tree TreePRG VectorTree
variable {κ B : ℕ} (G : Expand κ)

abbrev Extra (κ : ℕ) := Bool × Node κ
abbrev Batch (κ r : ℕ) := Fin r → Extra κ
abbrev Output (κ r : ℕ) := Block κ × Batch κ r
def spare (x : Block κ) : Extra κ := ((x false).ctrl, x true)

def push (b : Extra κ) (x : Output κ B) : Output κ (B+1) :=
  (x.1, Fin.cons b x.2)

def stretch : (B : ℕ) → Root κ → Output κ B
  | 0, s => (G s, fun i => Fin.elim0 i)
  | B+1, s => push (spare (G s)) (stretch B (G s false).seed)

theorem node_avg (f : Extra κ → Root κ → ℚ) :
    avg (fun x : Block κ => f (spare x) (x false).seed) =
    avg (fun b => avg (f b)) := by
  rw [← avg_equiv (Equiv.boolArrowEquivProd _).symm, avg_prod]
  rw [← avg_equiv (nodeEquiv κ), avg_prod, avg_comm f]
  apply congrArg avg
  funext s
  rw [avg_prod]
  rfl

theorem push_avg (f : Output κ (B+1) → ℚ) :
    avg (fun b => avg (fun x => f (push b x))) = avg f := by
  rw [avg_prod f]
  have eq (x : Block κ) : avg (fun v => f (x,v)) =
      avg (fun b => avg (fun w => f (push b (x,w)))) := by
    rw [← avg_equiv (Fin.consEquiv (fun _ : Fin (B+1) => Extra κ)), avg_prod]
    rfl
  simp only [eq, avg_prod (fun x : Output κ B => _)]
  rw [avg_comm]

theorem zero_avg (f : Output κ 0 → ℚ) :
    avg (fun x => f (x, fun i => Fin.elim0 i)) = avg f := by
  rw [avg_prod f]
  apply congrArg avg
  funext x
  have eq (y : Batch κ 0) : y = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
  simp_rw [eq, avg_const]

def cost : (B : ℕ) → (Output κ B → ℚ) → Block κ → ℚ
  | 0, f, x => f (x, fun i => Fin.elim0 i)
  | B+1, f, x => f (push (spare x) (stretch G B (x false).seed)) +
      avg (fun b => cost B (fun y => f (push b y)) x)

theorem add_gap (f g : Block κ → ℚ) :
    gap G (fun x => f x + g x) = gap G f + gap G g := by
  unfold gap avg
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

theorem mix_gap (f : Extra κ → Block κ → ℚ) :
    gap G (fun x => avg (fun b => f b x)) = avg (fun b => gap G (f b)) := by
  unfold gap
  rw [avg_sub, avg_comm (fun b s => f b (G s)), avg_comm f]

def batchGap (B : ℕ) (f : Output κ B → ℚ) : ℚ :=
  avg (fun s => f (stretch G B s)) - avg f

theorem telescope (B : ℕ) (f : Output κ B → ℚ) :
    batchGap G B f = gap G (cost G B f) := by
  induction B with
  | zero =>
    unfold batchGap gap
    simp only [stretch, cost, zero_avg]
  | succ B ih =>
    let h := fun x : Block κ => f (push (spare x) (stretch G B (x false).seed))
    let a := fun b y => f (push b y)
    change batchGap G _ _ =
      gap G (fun x => h x + avg (fun b => cost G B (a b) x))
    rw [add_gap, mix_gap]
    simp_rw [← ih]
    unfold batchGap gap h a
    rw [avg_sub, node_avg (fun b s => f (push b (stretch G B s))), push_avg]
    simp only [stretch]
    ring

/-- R is the least integer with enough spare bits. -/
def rounds (κ B : ℕ) := (B + κ + 1) / (κ + 2)

theorem enough (κ B : ℕ) : B ≤ rounds κ B * (κ+2) := by
  unfold rounds
  have hm := Nat.mod_lt (B+κ+1) (by omega : 0 < κ+2)
  have hd := Nat.div_add_mod' (B+κ+1) (κ+2)
  omega

theorem least {r : ℕ} (h : B ≤ r * (κ+2)) : rounds κ B ≤ r := by
  unfold rounds
  have ha := Nat.div_mul_le_self (B+κ+1) (κ+2)
  by_contra h'
  have hm := Nat.mul_le_mul_right (κ+2) (show r+1 ≤ (B+κ+1)/(κ+2) from by omega)
  rw [Nat.add_mul, one_mul] at hm
  omega

/-- Two controls followed by the bits of the spare seed. -/
def chunk (x : Extra κ) : Payload (κ+2) :=
  Fin.cons x.1 (Fin.cons x.2.ctrl (fun i : Fin κ => (BitVec.ofFin x.2.seed).getLsbD i.val))

theorem chunk_inj : Function.Injective (chunk (κ := κ)) := by
  rintro ⟨b,⟨s,d⟩⟩ ⟨b',⟨s',d'⟩⟩ h
  simp only [chunk, Fin.cons_inj] at h
  have hs : s = s' := bits_inj.mp (by unfold bits; rw [h.2.2])
  rw [hs, h.1, h.2.1]

def flatten {r : ℕ} (p : Batch κ r) : Payload (r * (κ+2)) :=
  fun i => let j := finProdFinEquiv.symm i; chunk (p j.1) j.2

theorem flatten_inj {r : ℕ} : Function.Injective (flatten (κ := κ) (r := r)) := by
  intro p q h
  funext i
  apply chunk_inj
  funext j
  simpa [flatten] using congrFun h (finProdFinEquiv (i,j))

def splitAt {r : ℕ} (h : B ≤ r * (κ+2)) (p : Batch κ r) :
    Payload B × Payload (r * (κ+2) - B) :=
  (fun i => flatten p (Fin.castLE h i), fun i => flatten p ⟨B + i.val, by omega⟩)

theorem split_inj {r : ℕ} (h : B ≤ r * (κ+2)) :
    Function.Injective (splitAt (κ := κ) (r := r) h) := by
  intro p q eq
  apply flatten_inj
  funext i
  by_cases he : i.val < B
  · exact congrFun (congrArg Prod.fst eq) ⟨i,he⟩
  · have heq : i = ⟨B + (i.val-B), by omega⟩ := Fin.ext (by simp; omega)
    have hs := congrFun (congrArg Prod.snd eq) ⟨i.val-B,by omega⟩
    simpa only [splitAt, ← heq] using hs

def packing {r : ℕ} (h : B ≤ r * (κ+2)) :
    Batch κ r ≃ Payload B × Payload (r * (κ+2) - B) :=
  Equiv.ofBijective (splitAt h) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨split_inj h,by
    have hn := (Fintype.card_congr (nodeEquiv κ)).symm
    have hc : Fintype.card (Extra κ) = 2^(κ+2) := by
      rw [Fintype.card_prod, hn, Fintype.card_prod]
      simp only [Root, Fintype.card_fin, Fintype.card_bool, pow_succ]
      ring
    rw [Fintype.card_fun, hc, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
      ← pow_add, Nat.add_sub_of_le h, ← pow_mul, Nat.mul_comm]⟩)

def trim (B : ℕ) (x : Output κ (rounds κ B)) : Sample κ B :=
  (x.1, (splitAt (enough κ B) x.2).1)

theorem trim_avg (f : Sample κ B → ℚ) :
    avg (fun x : Output κ (rounds κ B) => f (trim B x)) = avg f := by
  rw [avg_prod, avg_prod f]
  apply congrArg avg
  funext x
  let p := packing (enough κ B)
  rw [← avg_equiv p.symm, avg_prod]
  change avg (fun b => avg (fun a => f (x,(p (p.symm (b,a))).1))) = _
  simp [avg_const]

theorem block_card (κ : ℕ) : Fintype.card (Block κ) = 2^(2*κ+2) := by
  rw [Fintype.card_fun, ← Fintype.card_congr (nodeEquiv κ), Fintype.card_prod]
  simp only [Root, Fintype.card_fin, Fintype.card_bool]
  rw [← pow_succ, ← pow_mul]
  congr 1
  ring

theorem sample_card (κ B : ℕ) : Fintype.card (Sample κ B) = 2^(2*κ+2+B) := by
  rw [Fintype.card_prod, block_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    ← pow_add]

def long (B : ℕ) : Long κ B := fun s => trim B (stretch G (rounds κ B) s)

/-- Choose one of R+1 generator calls uniformly. At earlier calls emit
independent chunks. At later calls use the real generator. -/
def reduce (f : Sample κ B → ℚ) (x : Block κ) :=
  cost G (rounds κ B) (fun y => f (trim B y)) x / ((rounds κ B : ℚ)+1)

theorem exact_gap (f : Sample κ B → ℚ) :
    VectorSecurity.gap (long G B) f = ((rounds κ B : ℚ)+1) * gap G (reduce G f) := by
  let F := fun y => f (trim B y)
  let R := (rounds κ B : ℚ)+1
  have hR : R ≠ 0 := by unfold R; positivity
  have start : VectorSecurity.gap (long G B) f = batchGap G (rounds κ B) F := by
    unfold VectorSecurity.gap batchGap F long
    rw [trim_avg]
  have div {A : Type} [Fintype A] (g : A → ℚ) :
      avg (fun x => g x / R) = avg g / R := by
    unfold avg
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    ring
  rw [start, telescope]
  unfold gap reduce
  rw [div (fun s => cost G (rounds κ B) F (G s)), div (cost G (rounds κ B) F),
    ← sub_div, mul_div_cancel₀ _ hR]

theorem cost_range (r : ℕ) (f : Output κ r → ℚ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (x : Block κ) : 0 ≤ cost G r f x ∧ cost G r f x ≤ (r : ℚ)+1 := by
  induction r with
  | zero => simpa [cost] using hf (x, fun i => Fin.elim0 i)
  | succ r ih =>
    let g := fun b => cost G r (fun y => f (push b y)) x
    have hg (b : Extra κ) : 0 ≤ g b ∧ g b ≤ (r : ℚ)+1 := ih _ (fun _ => hf _)
    have lo : 0 ≤ avg g := (avg_const (A := Extra κ) 0).symm.le.trans
      (avg_mono (fun b => (hg b).1))
    have hi : avg g ≤ (r : ℚ)+1 :=
      (avg_mono (g := fun _ : Extra κ => (r : ℚ)+1) (fun b => (hg b).2)).trans
        (avg_const (A := Extra κ) _).le
    rw [cost, Nat.cast_add, Nat.cast_one, show (r : ℚ)+1+1=1+(r+1) by ring]
    exact ⟨add_nonneg (hf _).1 lo, add_le_add (hf _).2 hi⟩

theorem reduce_range (f : Sample κ B → ℚ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (x : Block κ) : 0 ≤ reduce G f x ∧ reduce G f x ≤ 1 := by
  have h := cost_range G (rounds κ B) (fun y => f (trim B y)) (fun _ => hf _) x
  unfold reduce
  have hR : 0 < (rounds κ B : ℚ)+1 := by positivity
  rw [div_le_iff₀ hR, one_mul]
  exact ⟨div_nonneg h.1 hR.le, h.2⟩

section Client
open LiftPIR EdgeRetrieve
variable {q : ℕ} {X I J Q T Z : Type}
variable [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Fintype T] [Fintype Z]
variable (c : Q ≃ Root q) (e : J ≃ Fin B) (P : Scheme X I Q T J)
variable (p : Edge.Pivot (Slots I)) (h : Slots I)
variable (pick : Z → Bool → X × Bit) (judge : Judge I Z)

def test (world : Bool) (s : Finset (Slots I × Slots I))
    (d : Slots I × Slots I) : Block κ → ℚ :=
  reduce G (EdgeDirect.test (long G B) c e (LiftEdge.client P) p h
    (adversary κ B h pick judge) world s d)

theorem test_range [Nonempty T] [Nonempty Z] (world : Bool)
    (s : Finset (Slots I × Slots I)) (d : Slots I × Slots I) (x : Block κ) :
    0 ≤ test G c e P p h pick judge world s d x ∧
      test G c e P p h pick judge world s d x ≤ 1 :=
  reduce_range G _ (EdgeDirect.range _ _ _ _ _ _ _ _ _ _) x

def ListBounds (ε : ℚ) (world : Bool) : List (Slots I × Slots I) → Prop
  | [] => True
  | d :: ds =>
    |gap G (test G c e P p h pick judge world ds.toFinset d)| ≤ ε ∧
    ListBounds ε world ds

/-- One test per directed cut edge and challenge world. -/
def Bounds (ε : ℚ) : Prop :=
  ∀ world, ListBounds G c e P p h pick judge ε world (Edge.boundary h).toList

theorem lift_bounds (ε : ℚ) (bd : Bounds G c e P p h pick judge ε) :
    EdgeDirect.Bounds (long G B) c e (LiftEdge.client P) p h
      (adversary κ B h pick judge) (((rounds κ B : ℚ)+1) * ε) := by
  intro world
  have hyp := bd world
  generalize (Edge.boundary h).toList = ds at hyp ⊢
  induction ds with
  | nil => exact True.intro
  | cons d ds ih =>
    rw [ListBounds] at hyp
    rw [EdgeDirect.TreeBounds, exact_gap, abs_mul, abs_of_nonneg (by positivity :
      (0:ℚ) ≤ (rounds κ B : ℚ)+1)]
    exact ⟨mul_le_mul_of_nonneg_left hyp.1 (by positivity), ih hyp.2⟩

/-- The real serialized game using only κ → 2κ+2 pseudorandom expansion. -/
theorem privacy (ε : ℚ) (bd : Bounds G c e P p h pick judge ε) :
    |game (long G B) c e P p h pick judge false - game (long G B) c e P p h pick judge true| ≤
      4 * ((Fintype.card (Slots I) - 1 : ℕ) : ℚ) * ((q : ℚ) + 1) *
        ((rounds κ B : ℚ)+1) * ε := by
  rw [mul_assoc _ ((rounds κ B : ℚ)+1) ε]
  exact EdgeResult.privacy (long G B) c e P p h pick judge _
    (lift_bounds G c e P p h pick judge ε bd)

end Client
end EdgeStretch
