import GMP.Third.Extension
import GMP.Charge.Transport

/-! # A successful action fixes the arrays of the new date -/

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

def account (cap : ℕ) (y : h.Dated F) :=
  Tracks.bank (Press.wall k cap true) (Tracks.span n) y.ledger.time

def work (y : h.Dated F) (ids : Array ℕ) := Tracks.commit (y.data,ids)

def process (M : h.Station F ask c cap) (y : h.Dated F) (roll : Press.Roll W)
    (ids : Array ℕ) :=
  Vault.storeDay F (((roll,M.bundle y),(work y ids).1.2),y.ledger.time+1)

structure Updated (M : h.Station F ask c cap) (y y' : h.Dated F) (roll : Press.Roll W)
    (ids : Array ℕ) : Prop where
  same : Depth.Calendar.Follows (k+1) (M.day y) (M.day y') (work y ids).1.1
  stored : (M.process y roll ids).1 = ((y'.roll,M.bundle y'),y'.data)
  debit : (work y ids).2 + (M.process y roll ids).2 + account cap y' ≤
    Press.width k cap true * Tracks.cost (Time.width n) +
      Charge.refresh F n k cap + account cap y + 6

theorem Good.motion (ok : M.Good B y) (free : B.days < cap)
    (Y : (B.view true).Day Z)
    (reg : M.printer.online M.kit true ask c (B.next Y) (tomorrow y Y) roll)
    (ed : Tour.Edits (2*m+n) B.activeAt (B.next Y).activeAt ids)
    (bound : ids.size ≤ 4*Printer.multiple B true*(2*k+1)) :
    ∃ z, M.Good (B.next Y) z ∧ M.Updated y z roll ids := by
  obtain ⟨ℓ',future,step⟩ := ok.deck.born M.base.size M.capacity free Y reg ed bound
  obtain ⟨go,snap,eq,pay⟩ := ok.deck.commit Y M.base.size M.capacity free step future
    ok.seen ed bound
  obtain ⟨next,ready,today,price⟩ := M.prepare future.flight reg snap
  obtain ⟨valid,same⟩ := ok.arrive Y go future reg snap today
  have fixed : (B.next Y).days = y.ledger.time+1 := congrArg Nat.succ ok.flight.time.symm
  have stored := Vault.store_eq ready y.archive
  rw [fixed] at stored
  have identical : M.process y roll ids =
      (((roll,M.box,(Vault.later (y.archive,next)).1),(work y ids).1.2),
        (F.prepare.run (Vault.today M.box roll (B.next Y).days (work y ids).1.2)).2 + 6) := by
    rw [fixed]
    exact stored
  refine ⟨_,valid,⟨?_,congrArg Prod.fst identical,?_⟩⟩
  · unfold work
    rw [eq]
    exact same
  have fee := price.trans (Charge.refresh_le F n k future.limit)
  rw [identical]
  unfold account work
  dsimp only
  omega

end Station
end GMP.Panels.FrozenChart
