import Rank2.OnlinePrime.Loops
import Rank2.Forest.Micro

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineMicro
open Online
open Forest Forest.Circuit Forest.Micro Internal Internal.Frag
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t r : ℕ} {Z : Code A (Point d)} {X : Code A (Point m)}
  {q : Circuit.Reader A (Key m J T)}

@[macro_inline] def determinantEC [Fintype I] [Numbered I] [DecidableEq I]
    {p : Form A I I} (e : ∀ i j, EC (p i j) c a)
    (ha : a + 4 ≤ c) : EC (determinant p) c 0 := by
  emit_ec [e,@EC.totalOrd,@EC.productOrd]

@[macro_inline] def inverseEC [Fintype I] [Numbered I] [DecidableEq I]
    {p : Form A I I} (e : ∀ i j, EC (p i j) c a) (i j : I)
    (ha : a + 8 ≤ c) : EC (Frag.inverse p i j) c 0 := by
  emit_ec [e,@determinantEC]

@[macro_inline] def movingEC (i j : Line 2) (hc : 32 ≤ c) :
    EC (moving i j) c 0 := by
  emit_ec [@EC.totalOrd]

@[noinline,nospecialize] def evaluated : EC Micro.evaluate 256 32 := by
  emit_ec [@inverseEC,@determinantEC,@movingEC,@EC.totalOrd]

end Rank2.OnlineMicro

