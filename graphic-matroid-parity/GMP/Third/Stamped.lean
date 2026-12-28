import GMP.Third.Correct

/-! # Recovering both realizations of an upper position -/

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
variable {p u : Thick.Four} {rot rank : ℕ → ℕ}

def pivot (M : h.Station F ask c cap) (y : h.Dated F) (i j d : ℕ) (β : Fin 2) :=
  Vault.answer F (M.bundle y) i (false,Axis.atSide (Vault.top (M.files y) (k+1) j d) β)

theorem pivot_data (M : h.Station F ask c cap) (y : h.Dated F) (i j d : ℕ) :
    Vault.signals F (M.bundle y) n i (Vault.top (M.files y) (k+1) j d) =
      (Vault.raw (n,M.pivot y i j d 0),Vault.raw (n,M.pivot y i j d 1)) := rfl

namespace Good
variable (ok : M.Good B y) (sgn : Thick.Signed F)
include ok

theorem marked (idx : Thresholds.level n lane = d) (i j : ℕ) :
    (M.day y).marks i j lane =
      (Vault.raw (n,M.pivot y i j d 0),Vault.raw (n,M.pivot y i j d 1)) := by
  change Vault.wrote (M.files y) i j lane = _
  rw [Vault.recorded ok.stored,idx]
  exact M.pivot_data y i j d

include sgn
theorem pivot (lo : i ≤ j) (hj : j < y.ledger.time) (bound : d < k+1) (β : Fin 2) :
    Correct (y.route.spot i) false (h.realToken (rowOf (y.route.rows j) β (d+1)))
      (M.pivot y i j d β) := by
  let past := y.route.spot i
  let pick := rowOf (y.route.rows j) β (d+1)
  let pair := Vault.top (M.files y) (k+1) j d
  have stamp : h.Stamped false pick (Axis.atSide pair β) :=
    (ok.recorded.exactAt j hj d bound).top β
  obtain ⟨Y,_⟩ := ok.flight.step j hj
  obtain ⟨l,lev⟩ := Y.row β (i := d+1) bound
  have on : past.sense true pick := ok.flight.live lo hj.le l
  have req : Thick.Allowed past false (h.realToken pick) (Axis.atSide pair β).2 :=
    ⟨by rw [h.real_row]; exact on,
      fun _ => by rw [h.real_row,show h.rank pick = d+1 from lev]; omega,stamp.2⟩
  have eq : Thick.request false (h.realToken pick) (Axis.atSide pair β).2 =
      (false,Axis.atSide pair β) := by rw [Thick.request,h.real_row,← stamp.1]
  have got := ok.lookup sgn (lo.trans hj.le) req
  rw [eq] at got
  exact got

end Good
end Station
end GMP.Panels.FrozenChart
