import Rank2.OnlineLocal.FuseRun

/-! Install one relation, using the selected sweep only on a
strict reduction. All sparse control updates are budgeted. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Fusion
open Online Local Local.Flat Local.Fuse Large
variable {m : ℕ}

def changeFee (m : ℕ) := 3*toll m+512

theorem big (m : ℕ) : 128 ≤ changeFee m := by unfold changeFee;omega

def applyChange (s : Records m) (r : Note m) (o : Option (Change m)) :
    EF' (commit s.spec (note r) o) Records.spec (changeFee m) (toll m+64) := by
  cases o with
  | none => exact (EF'.exec (view:=Records.spec) EC.fst s).pad (by omega)
  | some d =>
    let x := (sweep s.route r.ends d).mono (d:=changeFee m)
      (by unfold changeFee fuseCost;omega) le_rfl
    let y := x.around (g:=fun _ => save d) ((enterAt m).mono (big m) le_rfl)
      (fun _ => (saveAt d).mono (big m) le_rfl)
    let z := y.mapRun (f:=record s.spec (note r) d) (out:=Records.spec)
      (s.set d.i r) (s.set_cost d.i r) (fun i => s.set_val d.i r i)
    exact z.pad (by omega)

def install (s : Records m) (r : Note m) (b : Bool) :
    EF' (Fuse.insert s.spec (note r) b) Records.spec (changeFee m) (3*toll m+144) := by
  let x := (decideChange s.route r.ends b).mono (big m) le_rfl
  let y := x.onData ((enterAt m).mono (big m) le_rfl)
  let z := y.bind (f:=commit s.spec (note r)) (out:=Records.spec) (applyChange s r)
  exact z.pad (by omega)

def enter (s : Records m) (r : Note m) :
    EF' (Book.enter s.spec (note r)) Records.spec (changeFee m) 0 :=
  EF'.test ((checkAt r.ends).mono (big m) le_rfl) (fun _ => install s r true)
    (fun _ => install s r false) (by unfold changeFee;omega)

end Rank2.OnlineLocal.Fusion
