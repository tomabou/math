import GMP.Epoch.Place
import GMP.Epoch.Reply

/-! # Snapshot properties independent of the position inside the batch -/

namespace GMP.Epoch

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart

variable {n m k c d j d₀ a₀ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W V X Y Z : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}
  {mode : Shelf.Mode} {D : Dispatch.Service V} {A : Room.Contact W V}

attribute [local irreducible] FrozenChart.pack
open GMP.Direct GMP.Near.Fixed 
open GMP.Hues.Private (Desk)
open GMP.Tour.History (Data)
open GMP.Console (Focus)

variable {F : Thick.Device W Data} {B : h.Bag} {u v₁ : Front (Row n m)}
  {r y i : Row n m} {sel : ℕ} {ban : Classes.Ban}
  {q : Near.Atlas.Store} {P : Tour.Points} {M : Near.Markers.Table}
  {T : h.Itinerary} {ℓ : Tracks.Ledger G} {out : Axis.Tape} {cap : ℕ}
  {f : Bool} {g : Row n m → Bool}
variable {p p' : Page F} {g' : Row n m → Bool} {e : Space F}
open GMP.Near.Engine (Prompt Batch)
open GMP.Near.Pure (Values)
open GMP.Panels.Dispatch (Request)
variable {α : Duo (Space F)} {st : α.Active} {x₁ x₂ : Batch 4} {o : Stock α x₁ x₂}
  {H : Near.Short.Menu × Near.Short.Menu} {vals : Values} {q₁ : Near.Tier.Request}
variable {b : Place h F ask c cap} {l l' : Sheet h F}
  {Z₀ : Commit.Positions (Row n m)} {Y₀ : (B.view true).Day Z₀}

attribute [local irreducible] FrozenChart.charts

namespace Place

theorem lib (b : Place h F ask c cap) : Trail.Valid h b.library := b.prepared.library

theorem thin (b : Place h F ask c cap) (small : d < k+1) : ThinBase h b.point d := by
  refine ⟨small,⟨b.library,b.lib⟩,?_⟩
  rw [Records.first_tree]
  exact b.base.first

theorem present (b : Place h F ask c cap) (l : Sheet h F) :
    Near.Stage.Present h (project (F:=F)) l.atlas (snap h u g (b.page l)) := by
  intro e he
  change Valid h u g (b.page l) e at he
  rw [he.desc]
  exact ⟨rfl,rfl⟩

theorem vista (b : Place h F ask c cap) (l : Sheet h F) :
    Near.Vista.Present (inputs F) (snap h u g (b.page l)) n m (h.pack.1.1,b.store)
      (b.today l) l.quick (flag g) := by
  have eq : ∀ e, (snap h u g (b.page l)).valid e →
      e = pack (b.page l) e.2.1 e.2.2.1 := fun e ok =>
    (show Valid h u g (b.page l) e from ok).desc
  constructor
  · intro e ok
    rw [eq e ok]
    rfl
  · intro e ok
    rw [eq e ok]
    rfl
  · intro e ok
    rw [eq e ok]
    rfl
  intro e he j hj
  rw [flag,dite_eq_left hj]
  exact (show Valid h u g (b.page l) e from he).seen ⟨j,hj⟩

namespace Good

variable (ok : b.Good B l)
include ok

theorem deck : b.printer.Daybook b.kit true ask c cap B l.route l.ledger :=
  ⟨ok.flight,⟨_,ok.localAt⟩,⟨_,ok.seen⟩,ok.limit⟩

theorem time : l.ledger.time ≤ cap := ok.flight.time.trans_le ok.limit

theorem trace : b.printer.Trace l.route (l.ledger.time*(k+1)) l.roll.2.2.1 := by
  rw [ok.flight.time]
  exact ok.localAt.2.2.1

theorem recorded : l.route.Recorded l.ledger.time l.roll.2.2.1 :=
  Printer.Trace.recorded ok.trace ok.flight

theorem actual : Tour.Realizes G B.activeAt l.ledger.rot (l.ledger.pos l.ledger.time) := by
  have real := l.ledger.real l.ledger.time le_rfl
  rw [ok.flight.tree _ le_rfl,ok.flight.stop] at real
  exact real

theorem advance (new : b.Good (B.next Y₀) l')
    (arrive : l'.route = l.route.arrive B.days Z₀ (B.next Y₀)) (x : Batch 4) :
    Near.Pure.Advances x.s (l.menu x) (l'.menu x) := by
  have next : l'.ledger.time = B.days+1 := new.flight.time
  refine ok.primed.advances new.primed _ ok.flight new.flight ok.trace new.trace
    (by rw [ok.flight.time,next];omega) ?_ ?_
  · intro i hi
    rw [ok.flight.time] at hi
    rw [arrive,Itinerary.arrive]
    exact (ite_eq_left hi.le).symm
  intro i hi
  rw [ok.flight.time] at hi
  rw [arrive,Itinerary.arrive]
  exact (ite_eq_left hi).symm

end Good
end Place

end GMP.Epoch
