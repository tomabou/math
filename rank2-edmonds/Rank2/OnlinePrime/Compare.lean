import Rank2.OnlinePrime.Palette
import Rank2.OnlinePrime.Slots
import Rank2.OnlinePrime.Pulse
import Rank2.Prime.Comparison

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePrime
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Scan
variable {d m : ℕ} {A B : Wire}

variable (s : Tools d m)

abbrev DecisionState (d m : ℕ) := Both (Source d m) (BoolMM.Result m)

def halfThird (i j : Fin m) : EC
    (address (A:=DecisionState d m) (.seq (.seq (.seq .snd .snd) .snd) .snd)
      (fun k => .seq .fst (localOrMove s.input i j k)) s.o) budget 64 := by
  emit_ec [@EC.scan,@localEC]

def halfSecond (i : Fin m) : EC
    (address (A:=DecisionState d m) (.seq (.seq (.seq .snd .snd) .snd) .fst) (fun j =>
      address (.seq (.seq (.seq .snd .snd) .snd) .snd)
        (fun k => .seq .fst (localOrMove s.input i j k)) s.o) s.o) budget 64 := by
  emit_ec [@EC.scan,@halfThird]

def halfFirst : EC
    (address (A:=DecisionState d m) (.seq (.seq .snd .snd) .fst) (fun i =>
      address (.seq (.seq (.seq .snd .snd) .snd) .fst) (fun j =>
        address (.seq (.seq (.seq .snd .snd) .snd) .snd)
          (fun k => .seq .fst (localOrMove s.input i j k)) s.o) s.o) s.o) budget 64 := by
  emit_ec [@EC.scan,@halfSecond]

def halfWitnessEC : EC (halfWitness s.input) budget 8400 := by
  change EC (dispatch s.o (Code.seq .fst (s.input.weight .half))
    (localOrMove s.input) (pass s.o)) _ _
  emit_ec [@halfFirst,@Tools.rule]

def fieldEC : EC (byField s.input) budget 32 := by
  emit_ec [@witnessEC,@slopeEC]

def fullWitnessEC : EC (fullWitness s.input) budget 5300 := by
  emit_ec [@enrichEC,@spreadEC,@fieldEC]

def recognizeEven : EC (evenRecognize s.input) budget 128 := by
  emit_ec [@testEC,@marksEC]

def recognizeOdd : EC (oddRecognize s.input) budget 128 := by
  change EC (Prime.chain (spreadDecision s.o)
    (Prime.chain (slopeDecision s.o) (full_bits s.input))) _ _
  emit_ec [@EC.scanGuarded,@postEC,@marksEC]

def recognizeEC : EC (fullRecognize s.input) budget 96 := by
  emit_ec [@normalization,@recognizeEven,@recognizeOdd]

def compareEC (need : Bool) : EC (comparison need s.input) budget 5500 := by
  emit_ec [@EC.scan,@halfWitnessEC,@marksEC,@fullWitnessEC,@recognizeEC]

end Rank2.OnlinePrime



