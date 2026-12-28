import GMP.Third.Pay
import GMP.Queries.Posts.Shift

/-! # One successful descent advances both query structures -/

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

attribute [local irreducible] Press.send Tracks.commit Vault.storeDay
open Printer (resultAt wordAt)
variable (Y : (B.view true).Day Z)

variable (ok : M.Good B y) (free : B.days < cap) (paired : Corridor.Paired (k+1) Z)
    (new : M.Good (B.next Y) y') (move : M.Succeeds y y' Z)
    (lo : ((B.next Y).view true).initial.Refines front)

include ok free paired new move lo
noncomputable def transition (cpu : Vault.Service F) (bits : Array Bool) :
    Posts.Transition (M.stage cpu B y).site (M.stage cpu (B.next Y) y').site front
      (Vault.writer cpu.total ask) (h.book bits) Z (k+1) (Charge.expense F n k cap c) where
  positive := Nat.succ_pos _
  bound := new.deck.limit_date.trans_le (Nat.le_pow_clog (by decide : 1 < 2) (cap+1))
  survive := lo
  persisted := fun _ log => log
  pendingAt := M.waiting y Z
  before := fun _ => started Z
  bank := M.bank y y' Y
  deposit := Press.pay_start _ _ _ _
  transfer := Press.pay_end _ _ _ _
  cost := Charge.feeAt F n k cap c
  amount := (Charge.expense_eq F n k cap c).le
  send := fun _ lt _ pre => waiting.run Y cpu free ok paired pre new move lo lt bits

theorem moves (cpu : Vault.Service F) (bits : Array Bool) :
    let put := Vault.writer cpu.total ask
    let C := (M.stage cpu B y).site.catalog (cpu.driver put)
    let C' := (M.stage cpu (B.next Y) y').site.catalog (cpu.driver put)
    Nonempty (Commit.Moves C C' front (h.book bits) Z (k+1) (Charge.expense F n k cap c)) :=
  (transition Y ok free paired new move lo cpu bits).moves rfl

end Station
end GMP.Panels.FrozenChart
