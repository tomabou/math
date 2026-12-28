import GMP.Sunrise.Start
import GMP.Horizon.Setup

/-! # The branch flag of a numerical batch -/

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

def late (tiny : Bool) : Shelf.Mode := if tiny then .packed else .plain

theorem thick (tiny : Bool) : (late tiny).thick = true := by
  cases tiny <;> rfl

theorem lower {tiny : Bool} (range : (late tiny).Range n (Driver.dist k)) :
    Time.scale n Time.cutoff < ((2*k+1 : ℕ) : ℝ) := by
  cases tiny <;> exact range.1

set_option exponentiation.threshold 10000 in
theorem tiny_eq {tiny : Bool} {b₀ : Place h F ask c (Capped.cap n k)}
    (sh : Budget.Shape n m k) (range : (late tiny).Range n (Driver.dist k))
    (done : Tiered.Built f h b₀.contact b₀.cluster b₀.point b₀.store
      (Capped.cap n k) c₀ extra x₁) : x₁.tiny = tiny := by
  rw [Batch.tiny,done.b_eq,done.n_eq,← NearCost.size sh (lower range)]
  cases tiny with
  | false => exact decide_eq_false range.2
  | true => exact decide_eq_true range.2

end GMP.Sunrise
