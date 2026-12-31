import Rank2.Meso.Channels
import Rank2.Auto.Emit

/-! A base accessor runs the fixed-order sum over the correction
factors. The two probe columns are read directly. -/
set_option autoImplicit false
namespace Rank2.OnlineDelay
open Online Forest Forest.Circuit Meso Meso.Delay

def leftEC (m n p a : ℕ) (i : Fin n) (j : Line m) :
    EC (Delay.left m n p a i j) 4096 0 := by emit_ec

def coreEC (m n p a : ℕ) (i j : Line m) :
    EC (Delay.core m n p a i j) 4096 0 := by emit_ec

def rightEC (m n p a : ℕ) (i : Line m) (j : Fin p) :
    EC (Delay.right m n p a i j) 4096 0 := by emit_ec

def readEC (m n p a : ℕ) (x : Key m (Channel p) Unit) :
    EC (Delay.base m n p a x) 4096 2 := by
  match x with
  | .core i j => exact EC.seq .fst (coreEC m n p a i j)
  | .terminal i (.inl j) => exact EC.seq .fst (rightEC m n p a i j)
  | .terminal i (.inr false) => unfold Delay.base; emit_ec
  | .terminal i (.inr true) => unfold Delay.base; emit_ec
  | .frozen j => exact (EC.lit (c:=4096) false).up (by decide)

end Rank2.OnlineDelay
