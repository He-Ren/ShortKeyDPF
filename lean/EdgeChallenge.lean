import EdgeIdeal
/-!
The reduction samples the client tape, the entire pad matrix, and fresh
coins for each auxiliary key pair.  At a boundary edge the attack sees
only *one* subkey. The simulation overwrites this one slot with a challenge.
The swap lemma ensures the fresh challenge coins have exactly the right law.
-/
noncomputable section
namespace Edge
open Finset TreePRG
variable {I V Q M T K R Z U E : Type}

def endpoint (right : Bool) (k : K × K) : K := if right then k.2 else k.1

def experiment [Fintype U] [Fintype R] (D : Two Q V K R)
    (right : Bool) (msg : U → Bool → Q × V) (judge : U → K → ℚ) (b : Bool) : ℚ :=
  avg fun u => avg fun r => judge u (endpoint right (D.gen (msg u b).1 (msg u b).2 r))

def challengeGap [Fintype U] [Fintype R] (D : Two Q V K R)
    (right : Bool) (msg : U → Bool → Q × V) (judge : U → K → ℚ) : ℚ :=
  |experiment D right msg judge false - experiment D right msg judge true|

def exchange [DecidableEq E] (e : E) : Equiv.Perm ((E → R) × R) where
  toFun := fun t => (Function.update t.1 e t.2, t.1 e)
  invFun := fun t => (Function.update t.1 e t.2, t.1 e)
  left_inv := by intro t; simp
  right_inv := by intro t; simp

theorem fresh [Fintype E] [DecidableEq E] [Fintype R] [Nonempty R]
    (e : E) (f : (E → R) → ℚ) :
    (avg fun tape : E → R => avg fun r => f (Function.update tape e r)) = avg f := by
  have h := avg_equiv (exchange (R := R) e) (fun t => f t.1)
  rw [avg_prod, avg_prod (fun t : (E → R) × R => f t.1)] at h
  simpa only [exchange, Equiv.coe_fn_mk, avg_const] using h

/-- The attack's tape z chooses both messages (via the outer bit) and the
acceptance test.  It may include arbitrary auxiliary information. -/
structure Attack (I K M Z : Type) where
  pick : Z → Bool → M
  test : Z → View I K → ℚ

abbrev Aux (I V R T Z : Type) := Z × T × Pads I V × Coins I R

def embed (right : Bool) (k : K) : Option K × Option K :=
  if right then (none, some k) else (some k, none)

variable [DecidableEq I]
def role (h : I) (e : I × I) := decide (e.1 = h)

variable [Fintype I]
theorem embed_endpoint (h : I) (e : I × I) (he : e ∈ boundary h) (k : K × K) :
    embed (role h e) (endpoint (role h e) k) = project h e k := by
  rcases (boundary_iff _ _).mp he with ⟨a,b⟩ | ⟨a,b⟩
  · have n : e.1 ≠ e.2 := by rw [b]; exact a
    simp [embed, endpoint, role, project, n, a, b]
  · have n : e.1 ≠ e.2 := by rw [a]; exact Ne.symm b
    simp [embed, endpoint, role, project, n, a, b, Ne.symm b]

variable [AddCommGroup V]

def ask (C : Client I Q V M T) (p : Pivot I) (dummy : Q × V)
    (A : Attack I K M Z) (world : Bool) (e : I × I)
    (u : Aux I V R T Z) (b : Bool) : Q × V :=
  let a := A.pick u.1 world
  if b then dummy else inputs p (C.qry a u.2.1) (C.payload a u.2.1) u.2.2.1 e

def answer (C : Client I Q V M T) (D : Two Q V K R) (p : Pivot I)
    (h : I) (dummy : Q × V) (A : Attack I K M Z) (world : Bool)
    (s : Finset (I × I)) (e : I × I) (u : Aux I V R T Z) (k : K) : ℚ :=
  let v := scene C D p h dummy s (A.pick u.1 world) u.2.1 u.2.2.1 u.2.2.2
  A.test u.1 (Function.update v e (embed (role h e) k))

def advance (s : Finset (I × I)) (e : I × I) (b : Bool) :=
  if b then insert e s else s

/-- A pointwise statement before averaging is useful for composing reductions. -/
theorem simulation (C : Client I Q V M T) (D : Two Q V K R) (p : Pivot I)
    (h : I) (dummy : Q × V) (A : Attack I K M Z) (world : Bool)
    (s : Finset (I × I)) (e : I × I) (he : e ∈ boundary h) (hs : e ∉ s)
    (u : Aux I V R T Z) (r : R) (b : Bool) :
    answer C D p h dummy A world s e u
      (endpoint (role h e) (D.gen (ask C p dummy A world e u b).1
        (ask C p dummy A world e u b).2 r)) =
    A.test u.1 (scene C D p h dummy (advance s e b) (A.pick u.1 world)
      u.2.1 u.2.2.1 (Function.update u.2.2.2 e r)) := by
  unfold answer
  dsimp only
  rw [embed_endpoint h e he]
  apply congrArg (A.test u.1)
  funext f
  by_cases eq : f = e
  · subst f
    cases b <;> simp [scene, observe, generate, replace, advance, ask, hs]
  · cases b <;> simp [scene, observe, generate, replace, advance, eq]

variable [Fintype T] [Fintype Z] [Fintype V] [Fintype R]

def acceptance (C : Client I Q V M T) (D : Two Q V K R) (p : Pivot I)
    (h : I) (dummy : Q × V) (A : Attack I K M Z) (world : Bool)
    (s : Finset (I × I)) : ℚ :=
  avg fun z => game C D p h dummy (A.test z) (A.pick z world) s

theorem exact_round [Nonempty R] (C : Client I Q V M T) (D : Two Q V K R) (p : Pivot I)
    (h : I) (dummy : Q × V) (A : Attack I K M Z) (world : Bool)
    (s : Finset (I × I)) (e : I × I) (he : e ∈ boundary h) (hs : e ∉ s)
    (b : Bool) :
    experiment D (role h e) (ask C p dummy A world e)
      (answer C D p h dummy A world s e) b =
    acceptance C D p h dummy A world (advance s e b) := by
  unfold experiment
  simp_rw [simulation C D p h dummy A world s e he hs]
  unfold acceptance game
  rw [avg_prod]
  congr 1
  funext z
  rw [avg_prod]
  congr 1
  funext t
  rw [avg_prod]
  congr 1
  funext m
  exact fresh e (fun r => A.test z (scene C D p h dummy (advance s e b)
    (A.pick z world) t m r))

end Edge
