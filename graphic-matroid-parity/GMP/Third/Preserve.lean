import GMP.Third.Registered
import GMP.Vault.Applied

/-! # Preparing a date and preserving all previously issued pivot addresses -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names UMP.HI
open GMP.Trail GMP.Shell.Meta GMP.Cost GMP.Queries GMP.Plugs Commit
open GMP.Tour.History (Data)
open GMP.Queries.Anchor (tokens Within)
open GMP.Queries.Channels
open scoped Classical Matrix

variable {n m k c i j d lane limit cap amount fee : ℕ}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit}
  {a : Frozen.Archive} {h : FrozenChart G s t k a}
  {W : Type} {F : Thick.Device W Data} {ask : Shelf.Get W}
  {B A : h.Bag} {T : h.Itinerary} {ℓ ℓ' : Tracks.Ledger G}
  {Z : Positions (Row n m)} {front : Front (Row n m)}
  {r w r₃ : Row n m} {e f : h.Badge}
  {sel : ℕ} {ban : Classes.Ban} {slot : Tracks.Badge}
  {tab : Classes.Table Tracks.Badge} {array : Posts.ArrayOf Tracks.Badge}
  {b : Bool} {N : ℕ} {β : Fin 2} {v : Plugs.Units}
  {L : Library} {S : Plugs.Store} {P : Tour.Points} {w₀ : W} {data : Data}
  {roll : Press.Roll W} {ids : Array ℕ} {bits : Array Bool}

attribute [local irreducible] pack

namespace Station
variable {M : h.Station F ask c cap} {y y' : h.Dated F}
variable {cpu : Vault.Service F} {desk : Vault.Desk F}
  {put : Posts.Writer (Vault.Desk F)}
variable {Y : (B.view true).Day Z} {next : F.Y}

theorem prepare (M : h.Station F ask c cap)
    (day : T.Travels true B ℓ)
    (reg : M.printer.online M.kit true ask c B T roll)
    (snap : ℓ.Present (Press.wall k cap true) (Tracks.span n) data) :
    let p := Vault.today M.box roll B.days data
    ∃ z, (F.prepare.run p).1 = (p,z) ∧ F.Good B (ℓ.pos ℓ.time) z ∧
      (F.prepare.run p).2 ≤ F.cost n * (B.days*(k+1)+1) := by
  have trace : T.Recorded B.days roll.2.2.1 := by
    rw [← day.time]
    refine Printer.Trace.recorded (E₀ := M.printer) ?_ day
    rw [day.time]
    exact reg.2.2.1
  exact M.exactAt.prepare M.known day trace reg.2.2.2 day.today (on_rank snap)

theorem survival (Y : (B.view true).Day Z) :
    (B.view true).initial.Refines ((B.next Y).view true).initial :=
  ⟨fun i hit => ((B.view true).keeps i).mpr
    (B.next_live Y ((((B.next Y).view true).keeps i).mp hit)),fun _ _ eq => eq⟩

namespace Good
variable (ok : M.Good B y)
include ok

theorem top (hj : j < y.ledger.time) (hd : d < k+1) :
    Vault.top (M.files y) (k+1) j d = (M.printer.printCell (y.route.rows j) d).1 := by
  have lt : j < B.days := hj.trans_eq ok.flight.time
  have eq := ok.localAt.2.2.1.cell j d hd ((Printer.atDate hd).mpr lt)
  change (Axis.lookup (y.roll.2.2.1,k+1,j,d)).1 = _
  simp only [Axis.lookup,eq,Option.getD_some]

theorem extended (go : y.ledger.Goes y'.ledger ids)
    (route : y'.route = y.route.arrive B.days Z A)
    (push : y'.archive = (Vault.later (y.archive,next)).1)
    (new : M.Good A y') :
    Depth.Calendar.Follows (k+1) (M.day y) (M.day y') ids := by
  have agreed : Vault.Agrees (M.files y) (M.files y') y.ledger.time :=
    Vault.agrees rfl rfl ok.old next push
  refine Vault.follows ok.stored new.stored agreed go ?_ ?_
  · rw [route,ok.flight.time]
    exact M.printer.saved _ _ _ _
  intro j hj d hd
  have later : j < y'.ledger.time := hj.trans_le ((Nat.le_succ _).trans go.time.ge)
  have lt := hj.trans_eq ok.flight.time
  rw [new.top later hd,ok.top hj hd,route]
  simp only [Itinerary.arrive,ite_eq_left lt]

end Good
end Station
end GMP.Panels.FrozenChart
