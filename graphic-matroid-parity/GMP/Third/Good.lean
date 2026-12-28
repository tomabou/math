import GMP.Third.Station

/-! # A completed day and its archived states -/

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

structure Good (M : h.Station F ask c cap) (B : h.Bag) (y : h.Dated F) : Prop where
  flight : y.route.Travels true B y.ledger
  localAt : M.printer.online M.kit true ask c B y.route y.roll
  seen : y.ledger.Present (Press.wall k cap true) (Tracks.span n) y.data
  limit : B.days ≤ cap
  old : Vault.Model (fun i => F.Good (y.route.spot i) (y.ledger.pos i)) y.ledger.time y.archive

namespace Good

variable (ok : M.Good B y)
include ok

theorem deck : M.printer.Daybook M.kit true ask c cap B y.route y.ledger :=
  ⟨ok.flight,⟨_,ok.localAt⟩,⟨_,ok.seen⟩,ok.limit⟩

theorem stored : Thresholds.Listed n (k+1) y.ledger.time (M.printer.pages y.route)
    (Vault.read (M.files y)) := by
  rw [ok.flight.time]
  exact ok.localAt.1

theorem priced (lt : i ≤ y.ledger.time) : Vault.Priced (M.bundle y) i (F.cost n) :=
  M.total.query M.base M.known (ok.old.2 i lt) M.words

theorem ready (pay : Vault.Formulas W amount) :
    Depth.Available (Vault.feed F M.total pay) Vault.read k (cap+1) (M.day y) (M.files y) :=
  Vault.available M.total pay ok.deck.limit_date.le (fun _ hi => ok.priced hi) ok.stored

theorem today : F.Good B (y.ledger.pos y.ledger.time) y.archive.2 := by
  have yes := ok.old.2 _ le_rfl
  rw [Vault.current ok.old,ok.flight.stop] at yes
  exact yes

theorem recorded : y.route.Recorded y.ledger.time (Vault.tape (M.files y)) := by
  refine Printer.Trace.recorded (E₀ := M.printer) ?_ ok.flight
  rw [ok.flight.time]
  exact ok.localAt.2.2.1

end Good
end Station
end GMP.Panels.FrozenChart
