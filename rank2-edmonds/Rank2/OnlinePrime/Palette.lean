import Rank2.OnlinePrime.Line
import Rank2.Forest.FiniteBits

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePrime
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Scan _root_.Rank2.Prime.PaletteBits
variable {d m : ℕ} {A B : Wire}

def rootEC (b : Bool) (i : Fin m) : EC (rootF (d:=d) b i) budget 32 := by
  emit_ec

def scaleEC (b : Bool) (o : Fin m) : EC (scaleF (d:=d) b o) budget 32 := by
  emit_ec

def squareEC (b : Bool) (o i j : Fin m) : EC (squareF (d:=d) b o i j) budget 32 := by
  emit_ec [@rootEC,@scaleEC]

def faultEC (o i j : Fin m) : EC (faultF (d:=d) o i j) budget 32 := by
  emit_ec [@rootEC,@squareEC]

def missEC (b : Bool) (o i j : Fin m) : EC (missingF (d:=d) b o i j) budget 32 := by
  emit_ec [@rootEC,@squareEC]

def labelEC (b : Bool) (o : Fin m) (a : Mark) (i j : Fin m) :
    EC (labelF (d:=d) b o a i j) budget 32 := by
  emit_ec [@rootEC,@scaleEC]

def violateEC (b : Bool) (a : Pair) (i j : Fin m) :
    EC (violationF (d:=d) b a i j) budget 32 := by
  emit_ec [@rootEC]

variable (s : Tools d m)

def normalization : EC (full_norm s.input) budget 32 := by
  unfold full_norm
  change EC (Frag.seek (fun t : Fin m × Fin m => faultF (d:=d) s.o t.1 t.2)
    (fun _ => stop s.o) (pass s.o)) _ _
  emit_ec [@EC.scan,@faultEC]

def inspectPalette (b : Bool) : EC (PaletteBits.inspect b s.input) budget 32 := by
  unfold PaletteBits.inspect
  change EC (Frag.seek (fun t : Fin m × Fin m => missingF (d:=d) b s.o t.1 t.2)
    (fun _ => stop s.o) (pass s.o)) _ _
  emit_ec [@EC.scan,@missEC]

def scoutEC (b : Bool) (a : Pair) : EC (scout b s.input a) budget 4352 := by
  unfold scout Star.Scout.seek
  refine (EC.seq (a:=32) ?_ (searchEC s)).up (by decide)
  change EC (Star.Scout.three (labelF (d:=d) b s.o a.1)
    (fun k j => labelF b s.o a.2 j k) (violationF b a)) _ _
  emit_ec [@labelEC,@violateEC]

def oneEC (b : Bool) (a : Pair) : EC (runOne b s.input a) budget 4608 := by
  change EC (dispatch s.o (scout b s.input a) (fun _ _ _ => stop s.o) (pass s.o)) _ _
  emit_ec [@EC.scan,@scoutEC]

def sweepEC (b : Bool) : EC (sweep b s.input (Merge.Formula.indices Pair)) budget 5000 :=
  Numbered.loop (P:=fun l => EC (sweep b s.input l) budget 5000)
    (fun _ => by rw [sweep]; exact s.signal.up (by decide))
    (fun a _ ih => by
      rw [sweep]
      exact ((oneEC s b a).keep (EC.cond (EC.snd.seq EC.fst) (fun _ => EC.snd)
        (fun _ => EC.fst.seq (ih ())))).up (by decide))

def marksEC (b : Bool) : EC (marks b s.input) budget 64 := by
  emit_ec [@inspectPalette,@sweepEC]

end Rank2.OnlinePrime

