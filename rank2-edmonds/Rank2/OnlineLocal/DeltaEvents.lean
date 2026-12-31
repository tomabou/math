import Rank2.OnlineLocal.DeltaTests

/-! Enumerate exactly the changed lines from the current mask and
the two sets of live coordinates.  The sparse sets stay persistent. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.DeltaRun
open Online Local.Delta
variable {m : ℕ}

def openedAt (s t : Records m) : EF (opened s.spec t.spec) (fee m) 1 := by
  have h : toll m+48 ≤ fee m := le_rfl
  unfold opened
  exact choose (a:=0) (fun i => bothAt (activeAt t (.seq .fst .snd) (by omega) i)
    (fun _ => negAt (oldAt s i) (by omega)) (by omega)) (by omega)

def closedAt (s t : Records m) : EF (closed s.spec t.spec) (fee m) 1 := by
  have h : toll m+48 ≤ fee m := le_rfl
  unfold closed
  exact choose (a:=0) (fun i => bothAt (oldAt s i)
    (fun _ => negAt (activeAt t (.seq .fst .snd) (by omega) i) (by omega)) (by omega)) (by omega)

def retiringAt (W : Wire) (s t : Routing m) :
    EF (retiring (W:=W) s.spec t.spec) (fee m) (2*toll m+64) :=
  ((retiredAt m).onData (EC.pair (maskAt W s.live) (maskAt W t.live))).pad (by omega)

def togglesAt (W : Wire) (s t : Records m) (S : Bag (Line m)) :
    EF (toggles (W:=W) s.spec t.spec S.view) (fee m) (3*toll m+80) := by
  let u := (openedAt s t).bind (out:=id)
    (f:=fun v => (closed s.spec t.spec).map (Prod.mk v))
    (fun v => (closedAt s t).map (Prod.mk v) (fun _ => rfl))
  exact (u.onData (EC.pair (.pair (maskAt W s.route.live)
    (maskAt W t.route.live)) (maskAt W S))).pad (by omega)

end Rank2.OnlineLocal.DeltaRun
