import GMP.Third.Feedback
import GMP.Vault.Service
import GMP.Mid.Card

/-! # One active record for each certified date -/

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

noncomputable def batch (M : h.Station F ask c cap) (cpu : Vault.Service F) :
    Depth.Batch (Vault.source F cpu.calls) (Vault.read_view F) (Vault.feed F cpu.total cpu.pay)
      cpu.engine.sys G k (cap+1) where
  sizes := Press.sizes M.base.size M.capacity
  level := h.rank
  charge := Vault.charge F (Time.width n)
  complete := (cpu.engine.correct G (Press.sizes M.base.size M.capacity)).some

noncomputable def stage (M : h.Station F ask c cap) (cpu : Vault.Service F) (B : h.Bag)
    (y : h.Dated F) : Depth.Date (M.batch cpu) where
  day := M.day y
  wall := Press.wall k cap true
  data := y.data
  stored := M.files y
  base := (B.view true).initial
  extra := Press.advance (cap-B.days) k M.fee
  labels := h.Printed M.store
  admit := fun _ p => p.range M.positive M.lib M.stored _ B true

theorem balance (M : h.Station F ask c cap) (cpu : Vault.Service F) :
    (M.batch cpu).plan.hunt + Vault.charge F (Time.width n) + 80 ≤ (M.batch cpu).plan.price :=
  (M.batch cpu).local_pay

theorem Good.complete (ok : M.Good B y) (cpu : Vault.Service F) :
    (M.stage cpu B y).Good :=
  ⟨ok.ready cpu.pay,ok.seen⟩

theorem live (inDate : (M.stage cpu B y).site.config desk) :
    ∃ ids, desk = (M.stage cpu B y).desk ids := inDate.2

theorem environment (inDate : (M.stage cpu B y).site.config desk) :
    ((Vault.currentShelf F).split desk).2 =
      (((M.box,y.archive.2),y.data),Bag.cells h M.store a.rows) := by
  obtain ⟨_,rfl⟩ := live inDate
  rfl

theorem address (inDate : (M.stage cpu B y).site.config desk) :
    ((Vault.currentDesk F).split desk).2 = ((M.box,y.archive.2),y.data) := by
  obtain ⟨_,rfl⟩ := live inDate
  rfl

end Station
end GMP.Panels.FrozenChart
