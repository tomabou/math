import Rank2.OnlineLocal.Pursue
import Rank2.OnlineLocal.Desk
import Rank2.OnlineLocal.Banks
import Rank2.ExpandPass.Short

/-! Cases of a completed expansion. A positive terminal test
produces a singleton request; a failed equation comparison both
updates the bank and emits the associated ticket. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Visit
open Online Local Local.Round Forest
variable {m d k c b : ℕ}

def feedAt (d m : ℕ) : EC (feed d m) 64 48 := by emit_ec

def muteAt (e : Device d m k c b) (u : Records m) (S : Bag (Line m)) (i : Line m) :
    EC (mute e.spec u.spec S.view i) (DeltaRun.bankFee m) 64 :=
  EC.pair .fst (.seq ((feedAt d m).mono (by unfold DeltaRun.bankFee;omega) le_rfl)
    (DeltaRun.disableAt e.label u S i))

abbrev Optional (m : ℕ) := Option (Jobs m)
noncomputable abbrev someJob {m : ℕ} := Option.map (@Bundle.spec m)

def banCost (m : ℕ) := 65+(2*toll m+price m+60)+1

def banAt (e : Device d m k c b) (u : Records m) (i : Fin m) (S : Bag (Fin m))
    (E : Bag (Line m)) (r : Line m) :
    FF' (Flow.send (V:=fun _ : Optional m => State d m)
      (some (ban u.spec i S.view r)) (mute e.spec u.spec E.view r))
      someJob (DeltaRun.bankFee m) (banCost m) := by
  let j := Bundle.forbid u i S r
  let a := FF'.send (V:=fun _ : Optional m => State d m) (view:=someJob) (some j.val)
    (muteAt e u E r)
  exact (FF'.charge j (Bundle.forbid_cost u i S r) a).relabel
    (by simp only [someJob,Option.map_some,j,Bundle.forbid_spec])

def stopAt (d : ℕ) (i : Fin m) (S : Bag (Fin m)) :
    FF' (Flow.label (A:=State d m) (some (Jobs.stop i S.view))) someJob c (price m+31) := by
  let j := Bundle.solo i S
  let a := FF'.label (A:=State d m) (view:=someJob) (c:=c) (some j.val)
  let z := FF'.charge j (Bundle.solo_cost i S) a
  exact z.relabel (by simp only [someJob,Option.map_some,j,Bundle.solo_spec]) |>.pad (by omega)

def judgeFee (m q c : ℕ) := testCost m q c + DeltaRun.bankFee m

def judgeAt (e : Device d m k c b) (u : Records m) (i : Fin m) (S : Bag (Fin m))
    (E : Bag (Line m)) : FF' (judge e.spec u.spec i S.view E.view) someJob
      (judgeFee m (k^2) c) (overhead m b + banCost m+1) := by
  let z := (checkAt e u i S).mono (c':=judgeFee m (k^2) c) (Nat.le_add_right ..) le_rfl
  unfold judge
  refine FF'.split (view:=someJob) (b:=banCost m) z (fun _ => ?_) (fun j => ?_)
  · exact (FF'.label (view:=someJob) none).pad (by unfold banCost;omega)
  · exact (banAt e u i S E j.2).mono (Nat.le_add_left ..) le_rfl

def examineFee (m q c : ℕ) := finalCost m q c + judgeFee m q c + 64
def examineExtra (m b : ℕ) := 1+(overhead m b + (overhead m b+banCost m+1)+1)+1

def examine (e : Device d m k c b) (u : Records m) (i : Fin m) (S : Bag (Fin m))
    (E : Bag (Line m)) : FF' (decideTrail e.spec u.spec i S.view E.view) someJob
      (examineFee m (k^2) c) (examineExtra m b) := by
  let z := (roomAt (State d m) k S).mono (c':=examineFee m (k^2) c) (by unfold examineFee;omega) le_rfl
  let x := (lastAt e u.route i S).mono (c':=examineFee m (k^2) c) (by unfold examineFee;omega) le_rfl
  unfold decideTrail
  refine FF'.ifBit (view:=someJob) (b:=overhead m b + (overhead m b+banCost m+1)+1)
    z (fun _ => ?_) (fun _ => ?_)
  · simp only [ite_true]
    refine FF'.split (view:=someJob) (b:=overhead m b+banCost m+1) x (fun _ => ?_) (fun _ => ?_)
    · exact (judgeAt e u i S E).mono (by unfold examineFee;omega) le_rfl
    · exact (stopAt d i S).pad (by unfold banCost;omega)
  · simp only [Bool.false_eq_true,ite_false]
    exact (FF'.label (view:=someJob) none).pad (by unfold banCost;omega)

end Rank2.OnlineLocal.Visit
