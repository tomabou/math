import GMP.Third.Preserve

/-! # Agreement of the historical state after one activation -/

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

noncomputable def tomorrow (y : h.Dated F) (Y : (B.view true).Day Z) :=
  y.route.arrive B.days Z (B.next Y)

theorem Good.extend (ok : M.Good B y) (Y : (B.view true).Day Z)
    (go : y.ledger.Goes ℓ' ids)
    (flight : (tomorrow y Y).Travels true (B.next Y) ℓ')
    (today : F.Good (B.next Y) (ℓ'.pos ℓ'.time) next) :
    Vault.Model (fun i => F.Good ((tomorrow y Y).spot i) (ℓ'.pos i)) ℓ'.time
      (Vault.later (y.archive,next)).1 := by
  rw [go.time]
  apply Vault.next ok.old
  · intro i hi z before
    have le : i ≤ B.days := hi.trans_eq ok.flight.time
    simp only [tomorrow,Itinerary.arrive,ite_eq_left le,go.pos _ hi]
    exact before
  rw [← go.time,flight.stop]
  exact today

theorem Good.arrive (ok : M.Good B y) (Y : (B.view true).Day Z)
    (go : y.ledger.Goes ℓ' ids)
    (future : M.printer.Daybook M.kit true ask c cap (B.next Y) (tomorrow y Y) ℓ')
    (reg : M.printer.online M.kit true ask c (B.next Y) (tomorrow y Y) roll)
    (snap : ℓ'.Present (Press.wall k cap true) (Tracks.span n) data)
    (today : F.Good (B.next Y) (ℓ'.pos ℓ'.time) next) :
    let z : h.Dated F := ⟨tomorrow y Y,ℓ',roll,(Vault.later (y.archive,next)).1,data⟩
    M.Good (B.next Y) z ∧ Depth.Calendar.Follows (k+1) (M.day y) (M.day z) ids := by
  let z : h.Dated F := ⟨tomorrow y Y,ℓ',roll,(Vault.later (y.archive,next)).1,data⟩
  have after : M.Good (B.next Y) z := ⟨future.flight,reg,snap,future.limit,
    ok.extend Y go future.flight today⟩
  exact ⟨after,ok.extended (Z := Z) (next := next) go rfl rfl after⟩

end Station
end GMP.Panels.FrozenChart
