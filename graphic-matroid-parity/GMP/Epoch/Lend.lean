import GMP.Epoch.Directory
import GMP.Epoch.Scene

/-! # Changes made by the private query, by a merge or by a deletion -/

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
variable {rate fund : ℕ} {lk : Link b α x₁ x₂ rate}

private theorem cancel (a b c : ℕ) : a+b+c ≤ a+c+b := by omega

private theorem add {s d x y : ℕ} (ok : s+x ≤ y+90) : s+(d+x) ≤ d+y+90 := by omega

namespace Link

variable (lk o B l fund)

set_option maxHeartbeats 52000 in
theorem lends : Direct.Lends h α.principal (family B l o lk fund) := by
  constructor
  · intro u z ready
    obtain ⟨_,g,_,hot⟩ := ready
    exact hot.view.listed
  intro u z ready v ref stable a listed
  obtain ⟨init,g,live,hot⟩ := ready
  let y : α.Active := (z.1,rewriteDesk z.2 a)
  have now := hot.edit ref (hot.view.replace stable listed)
  change pending B l o lk v y ∧
    balance l o lk fund v y + Direct.bank u z.2.2.1.1 ≤ balance l o lk fund u z + Direct.bank v a
  refine ⟨⟨init.trans ref,g,live,now⟩,?_⟩
  dsimp only [y]
  rw [now.charged fund,hot.charged fund]
  exact cancel (fund + o.credit (lk.values l g) z) (Direct.bank v a) (Direct.bank u z.2.2.1.1)

set_option maxHeartbeats 52000 in
theorem removes (edit : Writer α) :
    Direct.Machine.Removes h (α.machine edit) (family B l o lk fund) := by
  intro u z ready i keep
  obtain ⟨init,g,live,hot⟩ := ready
  let x := erase (z.2,h.rank i,i.val)
  change pending B l o lk (u.erase i) (z.1,x.1) ∧
    x.2 + balance l o lk fund (u.erase i) (z.1,x.1) ≤ balance l o lk fund u z + 90
  obtain ⟨fresh,paid⟩ := hot.view.discard keep
  have shrinks := u.refines_erase i
  have now := hot.edit shrinks fresh
  refine ⟨⟨init.trans shrinks,g,live,now⟩,?_⟩
  dsimp only [x]
  rw [now.charged fund,hot.charged fund]
  exact add (d := fund + o.credit (lk.values l g) z) paid

end Link

end GMP.Epoch
