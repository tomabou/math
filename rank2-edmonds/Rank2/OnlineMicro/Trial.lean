import Rank2.OnlineMicro.Sum
import Rank2.Forest.Attempt
import Rank2.UniformForest.Reader

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineMicro
open Online
open Forest Forest.Circuit Forest.Micro Internal Internal.Frag
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t r : ℕ} {Z : Code A (Point d)} {X : Code A (Point m)}
  {q : Circuit.Reader A (Key m J T)}

open Internal.Bundle Circuit.Palette
variable {i j : Fin m} {σ : Fin 2 → Fin m}

@[macro_inline] def trialEC (hd : 15 ≤ d) (z : EC Z c t)
    (i j : Fin m) (v : Choice) (l : Fin 2) (hc : t+8 ≤ c) :
    EC (trial hd Z i j v l) c 2 := by
  emit_ec [z]

@[macro_inline] def sampleEC {v : Fin 2 → Code A Scalar}
    (r : UniformForest.Reader q c t) (σ : Fin 2 → Fin m)
    (y : ∀ i, EC (v i) c 2) (hc : 256+t ≤ c) :
    EC (Micro.sample q σ v) c 64 := by
  emit_ec [r.slot,y,evaluated.mono (show 256 ≤ c by omega) le_rfl]

@[macro_inline] def wideEC (r : UniformForest.Reader q c t)
    (σ : Fin 2 → Fin m) (i : Line 2) (j : East m J) :
    EC (wide q σ i j) c t := by
  cases j <;> exact r.slot _

@[macro_inline] def correctEC (r : UniformForest.Reader q c t)
    (σ : Fin 2 → Fin m) (i : Line m) (j : East m J) (hc : t+64 ≤ c) :
    EC (correction q σ i j) c 0 := by
  emit_ec [r.slot,wideEC r σ,@sumLine]

@[macro_inline] def readEC (r : UniformForest.Reader q c t)
    (σ : Fin 2 → Fin m) (hc : t+64 ≤ c) :
    UniformForest.Reader (Micro.read q σ) c (t+2) := by
  refine ⟨?_,by omega⟩
  rintro (⟨i,j⟩|⟨i,j⟩|i) <;> emit_ec [r.slot,fun i j => correctEC r σ i j hc]

end Rank2.OnlineMicro

