import Rank2.OnlinePrime.Displacement
import Rank2.Prime.FlashRun

/-! Site changes and extraction of a triple of blocks. -/
set_option autoImplicit false
namespace Rank2.OnlinePrime
open Online Prime.Numeric.Flash
variable {m : ℕ}

abbrev budget := 1048576

def leftEC (i : Fin 3) (p q : Fin 2) : EC (left i p q) budget 24 := by
  emit_ec

def rightEC (i : Fin 3) (p q : Fin 2) : EC (right i p q) budget 24 := by
  emit_ec

def midEC (i j : Fin 3) (p q : Fin 2) : EC (mid i j p q) budget 24 := by
  emit_ec [@EC.totalOrd]

def entryEC (i j : Fin 3) (p q : Fin 2) : EC (entry i j p q) budget 8 := by
  emit_ec [leftEC,midEC,rightEC,@EC.totalOrd]

def outEC : EC out budget 8 := by
  emit_ec [entryEC]

def selectEC (i j : Fin m) (p : Fin 3) :
    EC (![Code.seq .snd .fst, Code.addr i, Code.addr j] p :
      Internal.Cut.SelectV (Focus m) m) budget 4 := by
  refine Fin.cases ?_ (fun x => ?_) p
  · exact (EC.snd.seq EC.fst).up (by decide)
  refine Fin.cases ?_ (fun x => ?_) x
  · exact (EC.addr i).up (by decide)
  refine Fin.cases ?_ (fun x => Fin.elim0 x) x
  exact (EC.addr j).up (by decide)

def pickEC (i j : Fin m) : EC (pick i j) budget 16 := by
  unfold pick
  exact ((EC.tab (fun p => EC.tab (fun q =>
    (EC.fst.read (selectEC i j p)).read (selectEC i j q)))).pair
    (EC.snd.seq EC.snd)).up (by decide)

end Rank2.OnlinePrime

