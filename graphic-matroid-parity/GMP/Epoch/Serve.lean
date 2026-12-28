import GMP.Epoch.Lend

/-! # The catalog offered to the search algorithm -/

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

noncomputable def fee (α : Duo (Space F)) (x₁ x₂ : Batch 4) (rate cap : ℕ) :=
  search α x₁ x₂ + overhead (rate*Near.Atlas.fee cap)

noncomputable def price (α : Duo (Space F)) (x₁ x₂ : Batch 4) (rate cap : ℕ) :=
  Direct.Machine.price (Direct.singleCost cap) (fee α x₁ x₂ rate cap)

private theorem augment {s t x y z p : ℕ} (paid : s+x ≤ y+p) :
    s+(z+x+t) ≤ z+y+t+p := by omega

namespace Link

variable (lk o fund)

attribute [local irreducible] answer Direct.request

theorem ordinaryLaw (ok : b.Good B l) (msg : Direct.Admissible B u r y sel ban) :
    Direct.OrdinaryLaw (family B l o lk fund u) (ordinary α) B u r y sel ban
      (fee α x₁ x₂ rate cap) := by
  intro off z valid
  obtain ⟨init,g,live,hot⟩ := valid
  obtain ⟨now,same,result,paid⟩ := hot.reply (lk.routed ok msg off live hot.view o)
  let x := answer α (z,Direct.request B r y sel ban)
  change pending B l o lk u x.1.1 ∧ Direct.Found _ x.1.2 ∧
    x.2 + balance l o lk fund u x.1.1 ≤ balance l o lk fund u z + fee α x₁ x₂ rate cap
  refine ⟨⟨init,g,live,now⟩,result,?_⟩
  dsimp only [x]
  rw [now.charged fund,hot.charged fund,same]
  exact augment paid

theorem serves (edit : Writer α) (ok : b.Good B l) :
    (α.machine edit).Serves B (family B l o lk fund) (Direct.singleCost cap)
      (fee α x₁ x₂ rate cap) := by
  refine ⟨lk.lends B o l fund,lk.removes B o l fund edit,?_,?_⟩
  · intro u st ready
    obtain ⟨ref,_,_,hot⟩ := ready
    exact Duo.access (α:=α) (st:=st) ok ref hot.view
  intro u r y sel ban msg
  exact lk.ordinaryLaw o fund ok msg

noncomputable def catalog (edit : Writer α) (B : h.Bag) (l : Sheet h F) :=
  (α.machine edit).catalog (family B l o lk fund) (lk.lends B o l fund)
    (lk.removes B o l fund edit) (price α x₁ x₂ rate cap) (Direct.Machine.affordable ..)

theorem supports (edit : Writer α) (ok : b.Good B l) :
    Dispatch.Supports (α.machine edit).dispatch (B.view true).virtual (lk.catalog o fund edit B l) :=
  (lk.serves o fund edit ok).support

theorem probes (edit : Writer α) (ok : b.Good B l) (u : Front (Row n m))
    (enough : Direct.singleCost cap+Console.extra ≤ d) (w : W) :
    (B.view true).ReadsAt (Console.consult W α.fields.entry)
      (Commit.funds (lk.catalog o fund edit B l) u d)
      (h.stems b.library a.rows b.point w) b.store :=
  (lk.serves o fund edit ok).probes b.lib b.stored b.point w u enough

end Link

end GMP.Epoch
