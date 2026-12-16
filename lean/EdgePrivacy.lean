import EdgeChallenge
/-!
Computational statement for the directed-edge compiler in the finite game.
The only distinguishing hypotheses concern explicit single-key tests,
one per ordered cut edge and per challenge world along a duplicate-free list.
-/
noncomputable section
namespace Edge
open Finset TreePRG
variable {I V Q M T K R Z : Type} [DecidableEq I] [Fintype I]
  [AddCommGroup V] [Fintype V] [Fintype T] [Fintype R] [Fintype Z]

/-- Only tests that actually arise in the ordered hybrid are needed.
Each test sees one key and internally samples every auxiliary coin. -/
def losses (C : Client I Q V M T) (D : Two Q V K R) (p : Pivot I)
    (h : I) (dummy : Q × V) (A : Attack I K M Z) (world : Bool)
    (ν : ℚ) : List (I × I) → Prop
  | [] => True
  | e :: es =>
    challengeGap D (role h e) (ask C p dummy A world e)
      (answer C D p h dummy A world es.toFinset e) ≤ ν ∧
    losses C D p h dummy A world ν es

/-- The original one-shot experiment without any dummy or hybrid. -/
def real (C : Client I Q V M T) (D : Two Q V K R) (p : Pivot I)
    (h : I) (A : Attack I K M Z) (world : Bool) : ℚ :=
  avg fun z => avg fun t => avg fun m => avg fun r =>
    let a := A.pick z world
    A.test z (observe h (generate D (inputs p (C.qry a t) (C.payload a t) m) r))

theorem initial (C : Client I Q V M T) (D : Two Q V K R) (p : Pivot I)
    (h : I) (dummy : Q × V) (A : Attack I K M Z) (world : Bool) :
    acceptance C D p h dummy A world ∅ = real C D p h A world := by
  simp only [acceptance, game, scene_real, real]

variable [Nonempty R]

theorem chain (C : Client I Q V M T) (D : Two Q V K R) (p : Pivot I)
    (h : I) (dummy : Q × V) (A : Attack I K M Z) (world : Bool)
    (ν : ℚ) (es : List (I × I)) (nodup : es.Nodup)
    (inside : ∀ e ∈ es, e ∈ boundary h)
    (budget : losses C D p h dummy A world ν es) :
    |real C D p h A world - acceptance C D p h dummy A world es.toFinset| ≤
       (es.length : ℚ) * ν := by
  induction es with
  | nil => simp [initial]
  | cons e es ih =>
    have he := inside e (List.mem_cons_self ..)
    have hs : e ∉ es.toFinset := by simpa using (List.nodup_cons.mp nodup).1
    rw [losses] at budget
    have one := budget.1
    unfold challengeGap at one
    rw [exact_round C D p h dummy A world es.toFinset e he hs false,
      exact_round C D p h dummy A world es.toFinset e he hs true] at one
    have tail := ih (List.nodup_cons.mp nodup).2
      (fun d hd => inside d (List.mem_cons_of_mem _ hd)) budget.2
    simp only [List.toFinset_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add tail one)

set_option maxHeartbeats 800000 in
theorem security {C : Client I Q V M T} (D : Two Q V K R) (p : Pivot I)
    {h : I} (pr : PrivatePIR C h) (dummy : Q × V) (A : Attack I K M Z)
    (ν : ℚ) (budget : ∀ world, losses C D p h dummy A world ν (boundary h).toList) :
    |real C D p h A false - real C D p h A true| ≤
      4 * ((Fintype.card I - 1 : ℕ) : ℚ) * ν := by
  have side (world : Bool) :=
    chain C D p h dummy A world ν (boundary h).toList (nodup_toList _)
      (fun _ he => mem_toList.mp he) (budget world)
  simp only [toList_toFinset, length_toList, boundary_card, Nat.cast_mul, Nat.cast_ofNat] at side
  have middle : acceptance C D p h dummy A false (boundary h) =
      acceptance C D p h dummy A true (boundary h) := by
    unfold acceptance
    congr 1
    funext z
    exact ideal D p pr dummy (A.test z) (A.pick z false) (A.pick z true)
  have left := side false
  rw [middle] at left
  have right := side true
  rw [abs_sub_comm] at right
  exact (abs_sub_le _ _ _).trans ((add_le_add left right).trans (le_of_eq (by ring)))

/-- A convenience version exposes the generated tests without the list API. -/
theorem security_all {C : Client I Q V M T} (D : Two Q V K R) (p : Pivot I)
    {h : I} (pr : PrivatePIR C h) (dummy : Q × V) (A : Attack I K M Z)
    (ν : ℚ) (budget : ∀ world s e, e ∈ boundary h → s ⊆ boundary h → e ∉ s →
      challengeGap D (role h e) (ask C p dummy A world e)
        (answer C D p h dummy A world s e) ≤ ν) :
    |real C D p h A false - real C D p h A true| ≤
      4 * ((Fintype.card I - 1 : ℕ) : ℚ) * ν := by
  apply security D p pr dummy
  intro world
  suffices ∀ es : List (I × I), es.Nodup → es.toFinset ⊆ boundary h →
      losses C D p h dummy A world ν es from
    this _ (nodup_toList _) (by simp)
  intro es
  induction es with
  | nil => simp [losses]
  | cons e es ih =>
    intro hd hs
    rw [List.nodup_cons] at hd
    rw [List.toFinset_cons, insert_subset_iff] at hs
    exact ⟨budget _ _ _ hs.1 hs.2 (by simpa using hd.1), ih hd.2 hs.2⟩

end Edge
