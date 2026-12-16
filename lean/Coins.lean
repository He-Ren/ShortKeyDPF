import Mean
import Hybrid

noncomputable section
namespace CoinsProof
open NestedHybrid

def reset {R : Type} (i : ℕ) (p : R) (t : Tape R) : Tape R :=
  fun j => if j = i then p else t j

def meanList {X : Type} (xs : List X) (f : X → ℚ) : ℚ :=
  (xs.map f).sum / (xs.length : ℚ)

end CoinsProof
