import Rank2.OnlineLocal.SeatLinks
import Rank2.Internal.PermitExclude

/-! Exclusion tests are either local slot comparisons or a sparse
record lookup followed by two live root comparisons. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.LensRun
open Online Local Local.Lens Internal
variable {m q : ℕ}

def withinAt (s : Seats m q) (i : Line m) :
    EC (within s.spec i) (Assign.fee m q+1) 3 := by
  have hc : 64 ≤ Assign.fee m q + 1 := by unfold Assign.fee;omega
  exact (Assign.start _ s).seq ((EC.cond (Assign.newSite q i.1) (fun _ => EC.flag false)
    (fun _ => EC.flag true)).mono hc le_rfl)

noncomputable def rootTest (j : Fin m) (e r : Line m) : Code (Flat.Weights m) Flag :=
  Frag.both (Frag.opposite (.isZero (.atIdx .arg e)))
    (Frag.both (.le (.number r.1.val) (.number j.val))
      (.le (.number j.val) (.number r.1.val)))

def rootAt (j : Fin m) (e r : Line m) : EC (rootTest j e r) 64 0 := by emit_ec

def belongsAt (R : Routing m) (j : Fin m) (e : Line m) :
    EC (belongs R.spec j e) 64 (toll m+25) :=
  let u := R.get e
  (EC.charge (a:=0) (b:=toll m+24) u (R.get_cost e) (rootAt j e u.val)).pad (by omega)

def ownerAt (u : Records m) (j : Fin m) (e : Line m) :
    EC (owner u.spec j e) (2*toll m+128) (toll m+1) := by
  let r := u.recs.read e
  refine (EC.charge (a:=0) (b:=toll m) r (u.read_cost e) ?_).pad (by omega)
  unfold owner
  rw [←u.read_val]
  change EC (match r.val.map note with
    | none => .flag false
    | some o => Frag.either (belongs u.route.spec j (o.ends.l.1,0))
        (belongs u.route.spec j (o.ends.l.1,1))) _ _
  cases r.val with
  | none => exact EC.flag false (by omega)
  | some o =>
    exact EC.cond ((belongsAt u.route j (o.ends.l.1,0)).mono (by omega) le_rfl)
      (fun _ => EC.flag true (by omega))
      (fun _ => (belongsAt u.route j (o.ends.l.1,1)).mono (by omega) le_rfl)
      (by rw [Nat.max_eq_right (Nat.zero_le _)];omega)

end Rank2.OnlineLocal.LensRun
