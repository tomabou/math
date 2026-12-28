import GMP.Sunrise.Begin
import GMP.Daybreak.Setup
import GMP.Direct.Plan
import GMP.Sunset.Invoice

/-! # The complete checked initialization of a late batch -/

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

def start (prep : Shelf.ReadWords W) (α : Duo (Space F)) :
    Direct.Setup W α.Active where
  run x := Cost.bind (Daybreak.prepare prep F x) fun v =>
    Cost.bind (Cost.frame α.launch v) fun y =>
    Cost.frame α.activate (y.1,0,y.2)
  checked := by
    have initial : Move Bit (fun z : Shelf.Prepared W × α.Ready => (z.1,(0:ℕ),z.2)) := by
      certify_cost
    exact .pipe (Daybreak.prepare_checked prep F)
      (.pipe (.frame α.launch_checked) (.input initial (.frame α.activate_checked)))

attribute [local irreducible] Daybreak.prepare

theorem start_eq (α : Duo (Space F)) (x : Shelf.Office W)
    (items : (Daybreak.prepare prep F x).1.2.1 = (Tiered.item x₁,Tiered.item x₂)) :
    let v := Daybreak.prepare prep F x
    let r := α.launch ((item x₁,item x₂),v.1.2.2)
    let y := α.activate (0,r.1)
    (start prep α).run x = ((v.1.1,y.1),v.2+(r.2+y.2+1)+1) := by
  dsimp only [start,Cost.bind,Cost.frame]
  rw [show (Daybreak.prepare prep F x).1.2 =
      ((item x₁,item x₂),(Daybreak.prepare prep F x).1.2.2) from Prod.ext items rfl]

variable {b₀ : Place h F ask c (Capped.cap n k)}

attribute [local irreducible] start

theorem launch (lk₀ : Link b₀ α x₁ x₂ rate) (good : b₀.Good h.emptyBag l)
    (time : l.ledger.time = 0)
    (init : let z := Daybreak.prepare prep F (Delta.opening h L w v U cmd true)
      z.1.1 = Shelf.static h L w v U ∧ z.1.2.1 = (Tiered.item x₁,Tiered.item x₂) ∧
      Epoch.Valid h (h.atStart true) (h.atStart true).keep (b₀.page l) z.1.2.2 ∧
      z.2 + Direct.bank (h.atStart true) z.1.2.2.2.1.1 +
        Press.advance (Capped.cap n k) k b₀.fee ≤ A₀*(m*Time.width n)) :
    ∃ o : Stock α x₁ x₂, Direct.Ready h (start prep α) (lk₀.registry o good) cmd L w v U ∧
      Direct.charge h (start prep α) (lk₀.registry o good) cmd L w v U ≤
        Sunset.capital α x₁ x₂ n m k (Capped.cap n k) c Epoch.coefficient
          Epoch.exponent Epoch.atlasFactor A₀ := by
  obtain ⟨base,items,page,paid⟩ := init
  obtain ⟨o,ok,cost⟩ := begin_spec lk₀ good time page paid
  refine ⟨o,?_,?_⟩
  · rw [Direct.Ready,start_eq α _ items]
    exact ⟨base,ok⟩
  · rw [Direct.charge,start_eq α _ items]
    exact cost

end GMP.Sunrise
