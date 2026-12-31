import Rank2.OnlineWeight.Round
import Rank2.OnlineWeight.Pack
import Rank2.OnlineWeight.Root
import Rank2.Prime.WeightBudget

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineWeight
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Weight BoolMM OnlinePrime
variable {d m : ℕ} {A B : Wire}


def removeEC (d : ℕ) (v : Fin m) : EC (remove d v) factor 64 := by emit_ec

@[macro_inline] def nextEC {q : Code (Deck d m) (Result m)}
    (f : Unit → EC q factor 512) (v : Fin m) : EC (follow q v) factor 0 :=
  (EC.snd.seq EC.fst).cond (fun _ => EC.snd)
    (fun _ => (EC.fst.seq (removeEC d v)).seq (f ())) (by decide)

variable (b : UniformMM.Config) {k : ℕ} (hk : 2 ≤ k) (d : ℕ) (o : Fin m) (r : Rule)
include hk

def stepLoop (n t : ℕ)
    (ih : Unit → EC (Weight.loop n o (OnlineBool.library b k d m) r t) factor 512) :
    EC (Weight.decide n o (OnlineBool.library b k d m) r
      (Weight.loop n o (OnlineBool.library b k d m) r t)) factor 64 :=
  EC.scan (fun v => show EC (costly d n v) factor 32 by emit_ec)
    (fun v => ((show EC (ready d v) factor 32 by emit_ec).seq
      (roundEC b hk d o r)).keep (nextEC ih v))
    (fun _ => sparseEC d n o r) (by decide)

def loopEC (n u : ℕ) : EC (Weight.loop n o (OnlineBool.library b k d m) r u) factor 512 :=
  descend (P:=fun t => EC (Weight.loop n o (OnlineBool.library b k d m) r t) factor 512)
    (fun _ => by rw [Weight.loop]; emit_ec)
    (fun t ih => by
      rw [Weight.loop]
      exact ((prepEC d m).keep (stepLoop b hk d o r n t ih)).up (by decide)) u

noncomputable def withRoot (b : UniformMM.Config) (k d : ℕ) (o : Fin m) (r : Rule) (u : ℕ) :=
  Weight.run (u*u*u) u o (OnlineBool.library b k d m) r

def withRootEC (u : ℕ) : EC (withRoot b k d o r u) factor 640 :=
  ((show EC (start d m) factor 64 by emit_ec).seq (loopEC b hk d o r _ u)).up (by decide)

def runEC : EC (Weight.run (cutoff m) (root m) o (OnlineBool.library b k d m) r)
    budget 8192 := by
  obtain ⟨hv,hw,hh⟩ := fourth_ok m
  have hm : AtLeast (withRoot b k d o r (root m)) m := by
    apply AtLeast.weaken (AtLeast.seq (AtLeast.pair (AtLeast.none _) (AtLeast.tab _)) (AtLeast.none _))
    simp
  exact (EC.prepare (fun _ => fourth m) hv hw hh (withRootEC b hk d o r) hm).mono
    (by decide) (by decide)

end Rank2.OnlineWeight

