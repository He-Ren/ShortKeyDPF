import Security

/-!
The actual channel experiment for root recursion. A corrupted role receives a
bit string. Channel positions are fixed and known, so the challenge test takes
only the list of selected packets in order. The independent field draw is
inside the count and is not passed separately to this test.
-/
noncomputable section
namespace RootPaper
open NestedDPF NestedDPF.Tree NestedHybrid TreePRG Compressed CompressedGame

variable {κ n d : ℕ} {K : Type} [Field K] [Fintype K]
variable (G : Expand κ) (zero : Root κ)
variable (hK : Fintype.card K = 2 ^ Budget.fieldBits d κ n)

abbrev Packet := List Bool

private theorem map_select {X Y : Type} (f : X → Y) (xs : List X) (want : ℕ → Bool) :
    (select want xs).map f = select want (xs.map f) := by
  induction xs generalizing want with
  | nil => rfl
  | cons x xs ih => cases h : want 0 <;> simp [select, h, ih]

/-- The coalition knows which role owns each selected packet. -/
theorem wire_roles (want : ℕ → Bool) (u : Input d κ n) (z : K) :
    (select want (gen G leaf u z)).map (fun k => k.1.index) =
      select want (List.range (d+2)) := by
  rw [map_select, Verified.roles]

/-- On the channel, projection acts directly on the serialized list. -/
def packets (want : ℕ → Bool) (u : Input d κ n) (z : K) : List Packet :=
  select want ((gen G leaf u z).map (wire hK))

/-- No seed or common field element is given separately to the receiver. -/
def decode (role : ℕ) (bytes : Packet) : Option (Local κ K) := by
  classical
  exact if h : ∃ k : Local κ K, k.1.index = role ∧ wire hK k = bytes then
    some (Classical.choose h) else none

omit [Field K] in
theorem decode_wire (k : Local κ K) :
    decode hK k.1.index (wire hK k) = some k := by
  classical
  have h : ∃ a : Local κ K, a.1.index = k.1.index ∧ wire hK a = wire hK k :=
    ⟨k,rfl,rfl⟩
  unfold decode
  rw [dif_pos h]
  exact congrArg some (wire_faithful hK (Classical.choose_spec h).1
    (Classical.choose_spec h).2)

/-- A server uses its channel position and its own query packet. -/
def reply (db : Root n → Bool) (role : ℕ) (bytes : Packet) : Bool :=
  match decode hK role bytes with
  | none => false
  | some k => Verified.answer G leaf d db k

theorem pir_correct_wire (hk : 0 < κ) (u : Input d κ n) (one : u.2.1 = true)
    (z : K) (db : Root n → Bool) :
    (List.zipWith (reply G hK db) (List.range (d+2))
      ((gen G leaf u z).map (wire hK))).foldr Bool.xor false = db u.1 := by
  have all (ks : List (Local κ K)) :
      (List.zipWith (reply G hK db) (ks.map (fun k => k.1.index))
        (ks.map (wire hK))).foldr Bool.xor false = Verified.retrieve G leaf d db ks := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      rw [List.map_cons, List.map_cons, List.zipWith_cons_cons, List.foldr_cons, ih]
      simp only [reply, decode_wire]
      rfl
  rw [← Verified.roles G leaf u z, all, Verified.pir_correct G leaf hk hK u one z db]

/-- One fixed adversary tape supplies the two alternatives and the final test. -/
structure Challenge (n : ℕ) where
  left : Root n × Bool
  right : Root n × Bool
  test : List Packet → Bool

def adapt (a : Challenge n) : Observer (Root n) (Root κ) K :=
  ⟨a.left, a.right, fun tag privateKeys =>
    a.test (privateKeys.map fun k => wire hK (k, tag))⟩

abbrev Coins (κ : ℕ) := Tape (NestedBridge.Coins (Root κ))
abbrev Draw (κ n : ℕ) := Challenge n × Coins κ

/-- All d+1 independent seed pairs are sampled with multiplicity. -/
def samples (d : ℕ) (A : List (Challenge n)) : List (Draw κ n) :=
  A.flatMap fun a =>
    (tapes (NestedBridge.pairs (finSpace (2^κ))) (zero,zero) (d+1)).map fun t => (a,t)

theorem sample_size (d : ℕ) (A : List (Challenge n)) :
    (samples zero d A).length = A.length * (2^κ * 2^κ)^(d+1) := by
  unfold samples
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, tapes_length,
      NestedBridge.pairs_length, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
    simp only [finSpace, List.length_finRange]

def asTrial (x : Draw κ n) : CompressedGame.Trial (Root n) (Root κ) K :=
  (adapt hK x.1, x.2)

omit [Field K] in
theorem samples_runs (A : List (Challenge n)) :
    runs d (A.map (adapt hK)) (finSpace (2^κ)) zero =
      (samples zero d A).map (asTrial hK) := by
  simp only [runs, samples, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def, asTrial]

/-- The two worlds share the tape in a signed difference of counts. -/
def wireCount (want : ℕ → Bool) (xs : List (Draw κ n)) : ℤ :=
  total xs (fun x => ∑ z : K,
    (bit (x.1.test (packets G hK want (Verified.actualInput d (asTrial hK x) x.1.left) z)) -
     bit (x.1.test (packets G hK want (Verified.actualInput d (asTrial hK x) x.1.right) z))))

theorem count_identical (want : ℕ → Bool) (xs : List (Draw κ n)) :
    wireCount G hK want xs =
      game (tree n G leaf) (tree κ G leaf) (packBits d n) d want
        (CW.encode (support G leaf d n)) (xs.map (asTrial hK)) := by
  have eq (x : Draw κ n) (m : Root n × Bool) (z : K) :
      x.1.test (packets G hK want (Verified.actualInput d (asTrial hK x) m) z) =
        (asTrial hK x).1.test (CW.encode (support G leaf d n)
          (packed (tree n G leaf) (tree κ G leaf) (packBits d n) d (asTrial hK x) m) z)
          (visible d want (asTrial hK x)) := by
    rw [packets, ← map_select, Verified.view_is_gen, List.map_map]
    rfl
  unfold wireCount game
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, total, total, ih]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    rw [eq, eq]
    rfl


/-- The only security hypotheses are the PRG gaps from the explicit reduction.
The count is normalized by the number of adversary tapes, seed tapes, and z's. -/
theorem wire_advantage (hk : 0 < κ) (h : ℕ) (ok : h ≤ d+1)
    (want : ℕ → Bool) (missing : want h = false)
    (A : List (Challenge n)) (ha : 0 < A.length) (ε : ℚ)
    (prg : CoinsProof.Bounds G zero d h
      (CoinsProof.attackers d h want (A.map (adapt hK))) ε) :
    let xs := samples zero d A
    |(wireCount G hK want xs : ℚ) / (xs.length * (Fintype.card K : ℚ))| ≤
      (2 * n + 4 * (min d h : ℕ) * (κ : ℚ)) * ε + 2 / (2 : ℚ)^κ := by
  have hx : 0 < (samples zero d A).length := by
    rw [sample_size]
    have hu : 0 < 2^κ := Nat.pow_pos (by decide)
    exact Nat.mul_pos ha (Nat.pow_pos (Nat.mul_pos hu hu))
  have bound := CoinsProof.security G zero hk hK h ok want missing (A.map (adapt hK)) ε prg
  dsimp only at bound ⊢
  rw [samples_runs, List.length_map] at bound
  rw [count_identical]
  exact bound hx

/-- A one-bit PIR challenge fixes the payload to one in both worlds. -/
structure Query (n : ℕ) where
  left : Root n
  right : Root n
  test : List Packet → Bool

def Query.challenge (a : Query n) : Challenge n :=
  ⟨(a.left,true), (a.right,true), a.test⟩

theorem pir_advantage (hk : 0 < κ) (h : ℕ) (ok : h ≤ d+1)
    (want : ℕ → Bool) (missing : want h = false)
    (A : List (Query n)) (ha : 0 < A.length) (ε : ℚ)
    (prg : CoinsProof.Bounds G zero d h
      (CoinsProof.attackers d h want ((A.map Query.challenge).map (adapt hK))) ε) :
    let xs := samples zero d (A.map Query.challenge)
    |(wireCount G hK want xs : ℚ) / (xs.length * (Fintype.card K : ℚ))| ≤
      (2 * n + 4 * (min d h : ℕ) * (κ : ℚ)) * ε + 2 / (2 : ℚ)^κ :=
  wire_advantage G zero hK hk h ok want missing (A.map Query.challenge)
    (by simpa only [List.length_map] using ha) ε prg

end RootPaper
