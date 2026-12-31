import Rank2.UniformForest.Proceed
import Rank2.UniformForest.LargeWire
import Rank2.UniformForest.GFFollow
import Rank2.OnlineStrips.Patch
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical


open OnlineRename Link
variable {e : Departure s} {D : Swing e} {H : Draft.Shape e.flight.ledger}


open OnlineSchedule OnlineAssets
namespace Handover
variable {B₀ : Berth m p} {q u : Thin.Choice (Fin p)} {l : Thin.Choice (Line m)}
    {g : Curtain D.Z (Swing.pivot s l)}


structure Locked (B : Berth m p) where
  known : Located B.state
  pin : Pins B.pins

def lock (x : Exterior.BerthData m p) : Run (Locked x.view) :=
  let v := x.state.saved.grouped
  ⟨⟨⟨x.state,v.val,rfl,(Saved.grouped_ok x.state.saved).val,x.opposed⟩,
    ⟨x.spots,x.valid⟩⟩,v.work,v.peak⟩

@[macro_inline] def regain (x : Exterior.BerthData m p) (hx : x.view = B₀) :
    Run (Locked B₀) :=
  Eq.mp (congrArg (fun y => Run (Locked y)) hx) (lock x)

theorem regain_ok (x : Exterior.BerthData m p) (hx : x.view = B₀) :
    OnlineLocal.Charge (regain x hx) (Saved.groupedW m) := by
  subst B₀
  exact ⟨(Saved.grouped_ok x.state.saved).work,
    Nat.eq_zero_of_le_zero (Saved.grouped_ok x.state.saved).peak⟩

structure Bench (s : Lane m p) where
  files : Protect.Files s
  before : Layout s.origin
  banked : Bits m
  listed : ∀ i, banked.get (atRoot s.origin i) = true ↔ i ∈ s.tracks.banked
  depth : ℕ
  held : depth = s.delay
  rows : Indexed s.I s.keyI
  cols : Indexed s.J s.keyJ
  column : Columns s.e
  finalMap : s.J → Fin p
  finalOK : finalMap = s.r
  ready : OnlineStrips.Ready s.cover
  cloth : Wire
  clothOK : cloth = s.cover.wire

structure Drafted (m p : ℕ) where
  lane : Guard (Lane m p)
  data : Bench lane.spec

noncomputable def Drafted.view (z : Drafted m p) := Scene.run z.lane.spec

end Handover
end Rank2.UniformForest.Interior
