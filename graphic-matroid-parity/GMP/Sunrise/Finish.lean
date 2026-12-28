import GMP.Sunrise.Choice
import GMP.Direct.Client

/-! # Uniformity and cost for the two late regimes -/

namespace GMP.Sunrise
open GMP.Epoch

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
variable {A₀ c₀ extra : ℕ}
attribute [local irreducible] Duo.launch Duo.activate

def Provides : Prop :=
  ∀ {W : Type} (ask : Shelf.Get W) (c : ℕ), ∃ F : Thick.Device W Data,
    Thick.WorksNear F ask c Tour.History.current rankBudget 2 ∧
    Thick.Total F (fun _ => F.coefficient) ∧ Thick.Signed F ∧ Thick.Transparent F

attribute [local irreducible] Capped.params Capped.cap Shelf.policy Shelf.epsilon
  Sunset.capital Daybreak.prepare start

theorem program (supply : Provides) (tiny : Bool) : Shelf.Conditional (late tiny) := by
  obtain ⟨W,prep,ask,c,read⟩ := Shelf.word_engine
  obtain ⟨F,works,total,sgn,tr⟩ := supply ask c
  obtain ⟨α,c₀,extra,rate,hc,extra_le,hl,hr,build⟩ := Horizon.supply F sgn tr total tiny
  obtain ⟨A₀,prepare⟩ := Daybreak.prepare_spec F works read c₀
  apply Direct.client (start:=start prep α) (D:=(α.machine (α.writer ask)).dispatch)
    (A:=Console.consult W α.fields.entry) (thick tiny) read
  intro d₀ a₀
  obtain ⟨j,K,nn,bill⟩ := Sunset.invoice α c Epoch.coefficient Epoch.exponent
    Epoch.atlasFactor A₀ c₀ extra rate d₀ a₀ hc hl hr
  refine ⟨j,K,nn,?_⟩
  intro n m k G s t a sh pos hs range h line named L lib w v U cert stored
  have lo := lower range
  obtain ⟨b,l,x,y,base,items,good,time,point,book,stock,page,left,right,paid⟩ :=
    prepare (cmd:=Shelf.policy n k) sh pos lo rfl line named lib cert stored
      (by unfold Shelf.policy Capped.params Driver.dist; rfl)
      (by unfold Shelf.policy Capped.params Capped.cap; rfl) hc extra_le
  obtain ⟨lk⟩ := build b left right
    (tiny_eq (b₀:=b) sh range left) (tiny_eq (b₀:=b) sh range right)
  obtain ⟨o,init,cost⟩ := launch (cmd:=Shelf.policy n k) (prep:=prep) (L:=L) (w:=w) (U:=U)
    (v:=v) (A₀:=A₀) lk good time ⟨base,items,page,paid⟩
  let d := d₀*batchWidth n m + Direct.singleCost (Capped.cap n k) + Console.extra
  refine ⟨lk.registry o good,d,init,?_,?_,lk.offers o good,?_⟩
  · exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · have pay : Direct.singleCost (Capped.cap n k)+Console.extra ≤ d := by
      unfold d
      rw [Nat.add_assoc]
      exact Nat.le_add_left _ _
    have law := lk.probe o good w pay
    rw [point,book,stock] at law
    exact law
  exact bill b sh lo rfl left right cost

theorem plain (supply : Provides) : Shelf.Conditional .plain := program supply false

theorem packed (supply : Provides) : Shelf.Conditional .packed := program supply true

end GMP.Sunrise
