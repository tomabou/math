import Rank2.OnlineLocal.Repaint
import Rank2.Cycle.Step

/-! Refresh the sparse pages, then publish the changed coordinates
and scan only the newly live constraints. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Session
open Online Local Local.Cycle Forest Registration
variable {d m k n c b : ℕ}

noncomputable abbrev Snapshot (d m k n : ℕ) := Both (Board d m k n) (History.Source d m k (7*m))
noncomputable def snapshot (d m k n : ℕ) : Code (Snapshot d m k n) (Tabletop d m k n) :=
  .pair .snd (.pair (.seq .fst (.seq .snd .fst))
    (.pair (.seq .fst (.seq .fst (Round.dict d m))) (.seq .fst (.seq .fst .snd))))

def snapAt (d m k n : ℕ) : EC (snapshot d m k n) 128 48 := by emit_ec

def fee (m k c b : ℕ) :=
  batchFee m k (7*m) c b + DeltaRun.bankFee m + Visit.passFee m k c b + 128

def extra (m b : ℕ) := Registration.extra m (7*m) b + 11*toll m+640

def applyAt (e : Worker d m k c b) (n : ℕ) (u : Page m k) (f : Bundle m) :
    FF' (applyBatch e.gear n (book u) f.spec) control (fee m k c b)
      (Registration.extra m (7*m) b + 11*toll m+512) := by
  have hc : 128 ≤ fee m k c b := by unfold fee;omega
  have he : batchFee m k (7*m) c b ≤ fee m k c b := by unfold fee;omega
  have hz : DeltaRun.bankFee m ≤ fee m k c b := by unfold fee;omega
  let x := (batch e.update f.requests u).mono he le_rfl
  let p := (FF'.after ((beginAt d m k n).mono hc le_rfl) (FF'.after EC.fst x)).retain
  let r := (snapAt d m k n).mono hc le_rfl
  refine (p.bind (next:=control) (b':=48+(11*toll m+380)+1)
    (q:=fun t => Flow.after (snapshot d m k n) (feedback e.gear n u.2.spec f.spec t))
    (fun t => FF'.after r ((feedbackAt e n u.2 f t).mono hz le_rfl))).pad (by omega)

def stepAt (e : Worker d m k c b) (n : ℕ) (u : Page m k) :
    FF' (step e.gear n (book u)) control (fee m k c b) (extra m b) := by
  have h : Visit.passFee m k c b ≤ fee m k c b := by unfold fee;omega
  let p := Visit.first ((Visit.passAt e.pass u.2).mono h le_rfl) (Extra m k n)
  exact (p.bind (q:=applyBatch e.gear n (book u)) (applyAt e n u)).pad
    (b:=extra m b) (by unfold extra;omega)

end Rank2.OnlineLocal.Session
