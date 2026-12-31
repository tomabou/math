import Rank2.OnlineInner.Dense
import Rank2.Internal.Catch
import Rank2.Auto.Polynomial

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Pulse
open Internal.Star.Flash

@[macro_inline] def adj {p : SquareF.Form A}
    (e : ∀ i j, EP (p i j)) (i j : Fin 2) : EP (SquareF.adj p i j) := by
  unfold SquareF.adj
  split <;> emit_ep [e]

def sideEP (i j : Fin 5) (p q : Fin 2) : EP (side i j p q) := by emit_ep
def centerEP (i j : Fin 5) (p q : Fin 2) : EP (center i j p q) := by emit_ep

def numeratorEP (i j : Fin 5) (p q : Fin 2) : EP (numerator i j p q) := by
  emit_ep [@adj,sideEP,centerEP]

def denominatorEP (i j : Fin 5) : EP (denominator i j) := by emit_ep [sideEP]

def conditionEP (t : Cond) : EP (condition t) := by
  rcases t with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|b
  · rw [condition];emit_ep [numeratorEP,denominatorEP]
  · rw [condition];emit_ep [@adj,numeratorEP,denominatorEP]
  · rw [condition];emit_ep [numeratorEP,denominatorEP]
  · cases b <;> rw [condition] <;> emit_ep [numeratorEP,denominatorEP]

def markEP (i : Mark) : EP (mark i) := by
  rcases i with _|j|j|t <;> rw [mark] <;> emit_ep [sideEP,conditionEP]

def rawEP (i : Option Bool) : EP (Radar.raw i) := by
  rcases i with _|b
  · rw [Radar.raw];emit_ep
  · cases b <;> rw [Radar.raw] <;> simp only [Radar.main,Radar.change,
      Bool.false_eq_true,ite_false,ite_true] <;> emit_ep

end Pulse

end Rank2.OnlineInner
