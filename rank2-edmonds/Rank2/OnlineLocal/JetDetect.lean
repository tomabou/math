import Rank2.OnlineLocal.JetPeak
import Rank2.OnlineLocal.PeelLoad

/-! Read the candidate coefficient from the two series and
supply those charged evaluations to the sparse chase. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Series
open Online Local Local.Sweep
variable {m : ℕ}

def testOrder (p : ℕ) (c : Peak) : EC (order (W:=Scalar) p c) 128 0 := by
  cases c with
  | none => exact EC.flag false
  | some w => rw [order];emit_ec

def whenAt (p q : ℕ) (c : Peak × Peak) : EC (maskEntry p q c) 128 0 :=
  EC.cond (EC.cond (testOrder p c.1) (fun _ => testOrder q c.2)
    (fun _ => EC.flag false)) (fun _ => EC.arg) (fun _ => EC.lit false)

def readExtra (m : ℕ) := 2*singleExtra m+30
def readMarkAt (S U : Bag (Fin m)) (z t : Selector m) (N p q : ℕ) (i : Line m) :
    EC (readMark S.view U.view z.spec t.spec N p q i) (singleFee m) (readExtra m) := by
  have hc : 128 ≤ singleFee m := by unfold singleFee;omega
  let u := (bothAt S U z t N i).afterBy (f:=maskEntry p q)
    (fun v => (whenAt p q v).mono hc le_rfl)
  exact u.finish.pad (by unfold readExtra;omega)

def chaseFee (m : ℕ) := toll m+1024+(readExtra m+2)+singleFee m

def detect (S U : Bag (Fin m)) (z t : Selector m) (N p q : ℕ) (u : Records m) (i : Line m) :
    EF (Sweep.detect S.view U.view z.spec t.spec N p q u.spec i) (chaseFee m+8) 75 := by
  have hc : singleFee m ≤ chaseFee m := by unfold chaseFee;omega
  let g (j : Line m) : EC (Code.seq (.snd : Code (Board m) _)
      (readMark S.view U.view z.spec t.spec N p q j))
      (chaseFee m) (readExtra m+2) :=
    (EC.seq .snd ((readMarkAt S U z t N p q j).mono hc le_rfl)).pad (by omega)
  exact PeelRun.detectAt (EC.fst.pad (by omega)) g u i (by unfold chaseFee;omega)

end Rank2.OnlineLocal.Series
