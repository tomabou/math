import GMP.Third.Motion
import GMP.Third.Sequence

/-! # The common successor for all external signal arrays -/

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

def waiting (M : h.Station F ask c cap) (y : h.Dated F) (Z : Positions (Row n m))
    (i : ℕ) (env : Vault.Desk F) :=
  ∃ ids, env = Thresholds.status n m k (cap+1) y.ledger.time
    ((wordAt h ask Z y.roll i,M.bundle y),Bag.cells h M.store a.rows) ids y.data

theorem started (Z : Positions (Row n m)) (inDate : (M.stage cpu B y).site.config desk) :
    M.waiting y Z 0 desk := by
  obtain ⟨ids,rfl⟩ := live inDate
  exact ⟨ids,rfl⟩

def finalRecord (M : h.Station F ask c cap) (y : h.Dated F) (Z : Positions (Row n m)) :=
  let r := resultAt h ask Z y.roll k
  let v := M.process y r.1.1 r.1.2.2
  Thresholds.status n m k (cap+1) y.ledger.time
    (v.1.1,Bag.cells h M.store a.rows) (work y r.1.2.2).1.1 v.1.2

def Succeeds (M : h.Station F ask c cap) (y y' : h.Dated F) (Z : Positions (Row n m)) :=
  let r := resultAt h ask Z y.roll k
  M.Updated y y' r.1.1 r.1.2.2

theorem Good.final (ok : M.Good B y) (free : B.days < cap)
    (paired : Corridor.Paired (k+1) Z) :
    ∃ z, M.Good (B.next Y) z ∧ M.Succeeds y z Z := by
  obtain ⟨_,reg,ed,bound,_⟩ := Printer.last Y paired M.makes ok.localAt
  exact ok.motion free Y reg ed bound

theorem Succeeds.change (move : M.Succeeds y y' Z) (cpu : Vault.Service F)
    (new : M.Good (B.next Y) y') (lo : ((B.next Y).view true).initial.Refines front) :
    Posts.Change (M.batch cpu).plan (M.stage cpu B y).site (M.stage cpu (B.next Y) y').site
      front (M.finalRecord y Z) := by
  unfold Succeeds at move
  dsimp only at move
  simp only [finalRecord,move.stored]
  exact Depth.Date.change (stage := M.stage cpu B y) move.same (new.complete cpu)
    ((survival Y).trans lo)

end Station
end GMP.Panels.FrozenChart
