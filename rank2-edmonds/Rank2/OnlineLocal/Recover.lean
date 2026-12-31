import Rank2.OnlineLocal.Trails
import Rank2.OnlineLocal.JetDetect
import Rank2.OnlineLocal.JetLeast
import Rank2.OnlineLocal.Questions
import Rank2.Contact.Input

/-! Recover both local realizing points needed to compare two
encountering trails. Reuse the same concrete reachability solver. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Visit
open Online Local Local.Round
variable {m k d c b : ℕ}

def collideFee (m : ℕ) := Series.leastFee m + Series.chaseFee m+8
def collideExtra (m : ℕ) := Series.leastExtra m+75+1

def collideAt (u : Records m) (S U : Bag (Fin m)) (z t : Selector m) (k : ℕ)
    (i : Fin m) :
    EF (Sweep.collide u.spec S.view U.view z.spec t.spec k i)
      (collideFee m) (collideExtra m) := by
  let v := (Series.leastAt S U z t k i).mono (d:=collideFee m) (by unfold collideFee;omega) le_rfl
  unfold Sweep.collide
  refine EF'.bind (out:=id) (b:=75) v (fun x => ?_)
  exact (Series.detect S U z t (2*(k^2+1)) x.p x.q u x.pos).mono
    (by unfold collideFee;omega) le_rfl

def viaSeed (d m : ℕ) : EC (Code.pair (readSeed d m) (core d m)) 64 48 := by emit_ec

def recoverFee (m q c : ℕ) := LensRun.stageFee m q + LensRun.pointFee m q + c + 64

def recoverExtra (m b : ℕ) := price m+43+(3*toll m+64)+1+(48+(b+24)+1)+1

def recoverAt (e : Device d m k c b) (R : Routing m) (i j : Fin m) (t : Reason m) :
    EC (recover e.spec R.spec i j t.spec) (recoverFee m (k^2) c) (recoverExtra m b) := by
  let f := recoverFee m (k^2) c
  have hc : 64 ≤ f := by unfold f recoverFee;omega
  have hp : LensRun.pointFee m (k^2) ≤ f := by unfold f recoverFee;omega
  have ht : LensRun.stageFee m (k^2) ≤ f := by unfold f recoverFee;omega
  let w := (stateStage d (k^2) t.before R (i,t.axis)).mono ht le_rfl
  let g := e.solve.mono (d:=f) (by unfold f recoverFee;omega) le_rfl
  unfold recover
  refine EF'.route w (b:=48+(b+24)+1) (fun p => ?_)
  exact EC.seq ((viaSeed d m).mono hc le_rfl) (LensRun.viaAt p.1 p.2
    (kit:=e.tools.spec) g (j,t.side) hp)

def coreAt (d m : ℕ) : EC (core d m) 64 8 := by emit_ec
def weightAt (d m : ℕ) : EC (weights d m) 64 8 := by emit_ec
def rawAt (d m : ℕ) : EC (raw d m) 64 8 := by emit_ec

def inputExtra (m b : ℕ) := 2*recoverExtra m b+48

def inputAt (e : Device d m k c b) (R : Routing m) (i j r : Fin m) (v w : Reason m) :
    EC (input (recover e.spec R.spec i r v.spec) (recover e.spec R.spec j r w.spec))
      (recoverFee m (k^2) c) (inputExtra m b) := by
  have hc : 64 ≤ recoverFee m (k^2) c := by unfold recoverFee;omega
  let z := (coreAt d m).mono hc le_rfl
  let y := (weightAt d m).mono hc le_rfl
  exact (EC.pair ((rawAt d m).mono hc le_rfl)
    (.pair (.pair z (.pair (recoverAt e R i r v) y))
      (.pair z (.pair (recoverAt e R j r w) y)))).pad
        (by unfold inputExtra;omega)

end Rank2.OnlineLocal.Visit
