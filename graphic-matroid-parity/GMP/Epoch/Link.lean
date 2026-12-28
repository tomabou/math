import GMP.Epoch.Page

/-! # Obligations connecting the numerical service to the batch -/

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

structure Link (b : Place h F ask c cap) (α : Duo (Space F)) (x₁ x₂ : Batch 4)
    (rate : ℕ) where
  values : Sheet h F → (Row n m → Bool) → Values
  launch : ∀ {S : Near.Bins.Snapshot (Space F)} {e : Space F}, S.valid e →
    let w := α.launch ((item x₁,item x₂),e)
    w.1.2 = e ∧ ∃ o : Stock α x₁ x₂, o.Cold S zero w.1 ∧
      w.2 + o.saved w.1 ≤ beginFee α x₁ x₂+1
  opens : ∀ {B : h.Bag} {l : Sheet h F} {u : Front (Row n m)} {g : Row n m → Bool}
      {V : Near.Short.Menu × Near.Short.Menu},
    b.Good B l → Near.Pure.Advances x₁.s V.1 (l.menu x₁) →
    Near.Pure.Advances x₂.s V.2 (l.menu x₂) →
    Opens α x₁ x₂ (snap h u g (b.page l)) V (menus l x₁ x₂) (values l g) l.ledger.time
  routed : ∀ {B : h.Bag} {l : Sheet h F} {u : Front (Row n m)} {g : Row n m → Bool}
      {e : Space F} {r y : Row n m} {sel : ℕ} {ban : Classes.Ban},
    b.Good B l → Direct.Admissible B u r y sel ban → (B.filterAt r y sel false).1 = false →
    Guard B g → Valid h u g (b.page l) e → ∀ o : Stock α x₁ x₂,
    Routed o B u g (b.page l) (menus l x₁ x₂) (values l g) e r y sel ban (rate*Near.Atlas.fee cap)

end GMP.Epoch
