import Rank2.OnlinePrime.Chart
import Rank2.Prime.FlashCost
import Rank2.OnlineFast.Separate

/-! One uniform table change. The grid has m² groups of five tests.
Every argument and every result is produced by an executed subroutine. -/
set_option autoImplicit false
namespace Rank2.OnlinePrime
open Online Prime.Numeric.Flash
variable {d m k : ℕ}

def vectorEC (r : Test) : EC (vector r) budget 8 :=
  ((polynomialRun r).vector 8 (by decide : 256 ≤ budget)).adjust (vector_eq r).symm

def packEC (m : ℕ) : EC (pack m) budget 8 := by
  emit_ec [@pickEC,vectorEC]

def tableEC (m : ℕ) : EC (table m) budget 8 := by
  emit_ec [@pickEC,outEC]

def shiftEC (d m : ℕ) : EC (applyShift d m) budget 64 := by
  emit_ec [tableEC]

def flashEC (hk : 2 ≤ k) (d m : ℕ) :
    EC (run (OnlineFast.avoidRows k d (count m) 7)) budget 1024 := by
  emit_ec [packEC,shiftEC,@OnlineFast.avoidRun]

end Rank2.OnlinePrime

