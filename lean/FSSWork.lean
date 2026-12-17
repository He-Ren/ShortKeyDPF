import PrefixFSS

/-!
Black-box work of the XOR constructions. A schedule lists point generators.
One entry carries one joint generation request and produces one local key
per party. Reading a local key performs one point evaluation. We count visits
to these two lists and measure the concatenation of fixed-width encodings.
Keys remain typed in memory. Parsing bit strings and the internal work of the
DPFs are separate costs.
-/

namespace FSSWork
open PrefixFSS

variable {I : Type} {n ℓ t d : ℕ} {L : ℕ → ℕ}

structure Codec (L : ℕ → ℕ) (D : DPF I ℓ d) where
  bits : D.Key → List Bool
  width : ∀ K, (bits K).length = L d
  faithful : Function.Injective bits

structure Job (I : Type) (n ℓ : ℕ) (L : ℕ → ℕ) where
  depth : ℕ
  D : DPF I ℓ depth
  code : Codec L D
  addr : Addr depth
  value : Payload ℓ
  tape : D.Tape
  project : Addr n → Addr depth

structure LocalKey (n ℓ : ℕ) where
  bits : List Bool
  read : Addr n → Payload ℓ

abbrev Plan (I : Type) (n ℓ : ℕ) (L : ℕ → ℕ) := List (Job I n ℓ L)

def generate (j : Job I n ℓ L) : I → LocalKey n ℓ :=
  let K := j.D.gen j.addr j.value j.tape
  fun p => ⟨j.code.bits (K p), fun x => j.D.eval p (K p) (j.project x)⟩

/-- The trace stores the replies of the joint DPF calls. -/
def gen (s : Plan I n ℓ L) := s.map generate

def keys (s : Plan I n ℓ L) (p : I) := (gen s).map fun K => K p

def pack (s : Plan I n ℓ L) (p : I) := (keys s p).flatMap LocalKey.bits

/-- An evaluator visits every local key and sums the replies. -/
def replies (ks : List (LocalKey n ℓ)) (x : Addr n) := ks.map fun k => k.read x

def eval (s : Plan I n ℓ L) (p : I) (x : Addr n) := (replies (keys s p) x).sum

def Checked (s : Plan I n ℓ L) (p : I) (x : Addr n) (calls bits : ℕ) (value : Payload ℓ) :=
  (gen s).length = calls ∧ (replies (keys s p) x).length = calls ∧
  (pack s p).length = bits ∧ eval s p x = value

variable {p : I} {x : Addr n}

private theorem single (j : Job I n ℓ L) :
    Checked [j] p x 1 (L j.depth)
      (j.D.eval p (j.D.gen j.addr j.value j.tape p) (j.project x)) := by
  simp [Checked, eval, pack, replies, keys, gen, generate, j.code.width]

private theorem append {s u : Plan I n ℓ L} {c b e f : ℕ} {v w : Payload ℓ}
    (hs : Checked s p x c b v) (hu : Checked u p x e f w) :
    Checked (s ++ u) p x (c + e) (b + f) (v + w) := by
  obtain ⟨h1,h2,h3,h4⟩ := hs
  obtain ⟨k1,k2,k3,k4⟩ := hu
  unfold Checked
  rw [← h1, ← k1, ← h3, ← k3, ← h4, ← k4]
  simp [gen, keys, replies, pack, eval]

private theorem many {s : Fin t → Plan I n ℓ L} {c b : Fin t → ℕ}
    {v : Fin t → Payload ℓ} (hs : ∀ j, Checked (s j) p x (c j) (b j) (v j)) :
    Checked (List.ofFn s).flatten p x (∑ j, c j) (∑ j, b j) (∑ j, v j) := by
  induction t with
  | zero => simp [Checked, gen, keys, replies, pack, eval]
  | succ t ih =>
    rw [List.ofFn_succ, List.flatten_cons, Fin.sum_univ_succ,
      Fin.sum_univ_succ b, Fin.sum_univ_succ v]
    exact append (hs 0) (ih (s := fun j => s j.succ)
      (c := fun j => c j.succ) (b := fun j => b j.succ)
      (v := fun j => v j.succ) (fun j => hs j.succ))

variable (D : (k : Fin n) → DPF I ℓ (n - k.val))
variable (C : ∀ k, Codec L (D k))

def depthSum (n : ℕ) (L : ℕ → ℕ) := ∑ k : Fin n, L (n - k.val)

def dcf (a : Addr n) (v : Payload ℓ) (r : ∀ k, (D k).Tape) : Plan I n ℓ L :=
  (List.ofFn fun k : Fin n =>
    [Job.mk (n-k.val) (D k) (C k) (target a k) (weight a v k) (r k) (fun z => high z k)]).flatten

theorem dcf_work (a : Addr n) (v : Payload ℓ) (r : ∀ k, (D k).Tape) (p : I) (x : Addr n) :
    Checked (dcf D C a v r) p x n (depthSum n L) (dcfEval D p (dcfGen D a v r p) x) := by
  unfold dcf depthSum dcfEval dcfGen
  convert many (c := fun _ : Fin n => 1) (p := p) (x := x)
    (s := fun k : Fin n => [Job.mk (n-k.val) (D k) (C k)
      (target a k) (weight a v k) (r k) (fun z => high z k)])
    (b := fun k => L (n-k.val))
    (v := fun k => (D k).eval p ((D k).gen (target a k) (weight a v k) (r k) p) (high x k))
    (fun _ => single _) using 1
  simp

variable (E : DPF I ℓ n) (F : Codec L E)

def point (a : Addr n) (v : Payload ℓ) (tape : E.Tape) : Plan I n ℓ L :=
  [Job.mk n E F a v tape id]

theorem interval_work (a b : Addr n) (v : Payload ℓ)
    (r s : ∀ k, (D k).Tape) (u : E.Tape) (p : I) (x : Addr n) :
    Checked (dcf D C a v r ++ dcf D C b v s ++ point E F b v u)
      p x (2*n + 1) (2*depthSum n L + L n)
      (dcfEval D p (dcfGen D a v r p) x + dcfEval D p (dcfGen D b v s p) x +
       E.eval p (E.gen b v u p) x) := by
  rw [two_mul, two_mul]
  exact append (append (dcf_work D C a v r p x) (dcf_work D C b v s p x))
    (single (Job.mk n E F b v u id))

theorem mpf_work (a : Fin t → Addr n) (v : Fin t → Payload ℓ) (r : Fin t → E.Tape)
    (p : I) (x : Addr n) :
    Checked (List.ofFn fun j => point E F (a j) (v j) (r j)).flatten p x t (t * L n)
      (∑ j, E.eval p (E.gen (a j) (v j) (r j) p) x) := by
  have H := many (c := fun _ : Fin t => 1) (b := fun _ => L n)
    (s := fun j => point E F (a j) (v j) (r j)) (p := p) (x := x)
    (v := fun j => E.eval p (E.gen (a j) (v j) (r j) p) x)
    (fun j => single (Job.mk n E F (a j) (v j) (r j) id))
  simpa using H

def bins (a : Fin t → Addr n) (v : Fin (t+1) → Payload ℓ)
    (r : Fin t → ∀ k, (D k).Tape) :=
  (List.ofFn fun j : Fin t => dcf D C (a j) (v j.castSucc + v j.succ) (r j)).flatten

def raw (v : Payload ℓ) : List Bool := List.ofFn fun i => decide (v i = 1)

/-- The separately supplied last-bin share is appended to the point
keys and XORed into the answer. It incurs no DPF call. -/
theorem bins_work (a : Fin t → Addr n) (v : Fin (t+1) → Payload ℓ)
    (r : Fin t → ∀ k, (D k).Tape) (p : I) (x : Addr n) (last : Payload ℓ) :
    let s := bins D C a v r
    (gen s).length = t * n ∧ (replies (keys s p) x).length = t * n ∧
    (pack s p ++ raw last).length = t * depthSum n L + ℓ ∧
    last + eval s p x = last + ∑ j : Fin t, dcfEval D p
      (dcfGen D (a j) (v j.castSucc + v j.succ) (r j) p) x := by
  have H := many (c := fun _ : Fin t => n) (b := fun _ => depthSum n L)
    (s := fun j => dcf D C (a j) (v j.castSucc + v j.succ) (r j)) (p := p) (x := x)
    (v := fun j => dcfEval D p (dcfGen D (a j) (v j.castSucc + v j.succ) (r j) p) x)
    (fun j => dcf_work D C _ _ _ p x)
  simpa [Checked, bins, raw] using H

end FSSWork

#print axioms FSSWork.dcf_work
#print axioms FSSWork.interval_work
#print axioms FSSWork.mpf_work
#print axioms FSSWork.bins_work
