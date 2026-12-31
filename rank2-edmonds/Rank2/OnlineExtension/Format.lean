import Rank2.Assembly.Launch
import Rank2.Auto.Emit
import Rank2.OnlineLocal.IterateCode

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.OnlineExtension
open Online Assembly Extension Compress Polynomial
variable {d m n p C c a b t u v w l r h j G k i : ℕ}
    {K : Type} {X Y Z : ℝ} {δ ε : ℝ} {P Q H : ℕ[X]}
    {q s : Pass d m} {f : Inspect m} {full : Bool}

def baseCell (i j : Box m) : EC (staticEntry i j) 128 32 := by
  cases i <;> cases j <;> emit_ec

def leftCell (i : Box m) (j : Line m) : EC (factorL i j) 128 32 := by
  cases i <;> emit_ec

def rightCell (i : Line m) (j : Box m) : EC (factorR i j) 128 32 := by
  cases j <;> emit_ec

def packEC (m : ℕ) : EC (Assembly.format m) 128 32 := by
  emit_ec [@baseCell,@leftCell,@rightCell]

def startEC (d m : ℕ) : EC (Assembly.start d m) 128 48 := by
  emit_ec [packEC]

def maskedEC (i : Fin m) : EC (maskedValue i) 128 4 := by
  emit_ec

def itemEC (i j : Fin (side m)) : EC (item i j) 128 32 := by
  unfold item
  cases box m j <;> emit_ec [@maskedEC]

def readEC (m : ℕ) : EC (Code.matrix (item (m:=m))) 128 4 := by
  emit_ec [@itemEC]

@[macro_inline] def scoreEC (e : EC f c 0) (hc : 128 ≤ c) : EC (score f) c 8 := by
  unfold score
  exact ((readEC m).mono hc le_rfl |>.seq (e.seq .fst)).mono le_rfl (by decide)

def exchangeEC (d m : ℕ) : EC (exchange (d:=d) (m:=m)) 128 32 := by
  emit_ec

@[macro_inline] def checkEC (e : EC q c b) (r : EC f c 0) (hc : 128 ≤ c) :
    EC (execute q f) c (b+96) := by
  have a : EC (score f) c 8 := scoreEC r hc
  have x : EC (exchange (d:=d) (m:=m)) c 32 := (exchangeEC d m).mono hc le_rfl
  emit_ec [e,a,x]

@[macro_inline] def launchEC (e : EC q c b) (r : EC f c 0) (hc : 128 ≤ c) :
    EC (Assembly.launch q f) c (b+192) := by
  have a : EC (execute q f) c (b+96) := checkEC e r hc
  have x : EC (Assembly.start d m) c 48 := (startEC d m).mono hc le_rfl
  emit_ec [a,x]

end Rank2.OnlineExtension
