import Rank2.UniformForest.MainGo
import Rank2.UniformForest.MainIn
import Rank2.UniformForest.SettleWidth
import Rank2.OnlineLoop.Pass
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

open Swing 
universe u₀
variable {ι : Type u₀} {α : Type 1} {V : ι → Wire} {z : α → ι}
    {R : Flow A V} {N : ℕ}


open Space
variable {r : Link A e d n} {w : Code A (Expansion.Columns m p)}
    {i : Code A (Supply e q u)} {y : Code A (Extended s.I (Line m) l)}
    {k : Code A (Cup.Pair n D.Z (pivot s l))} {o : Code A g.wire}


open OnlineStrips
set_option maxHeartbeats 860000
set_option maxRecDepth 15000


namespace Settle

variable (F : Guard Rates) (J : Guard (Design m n p))
    (g₀ : Guard (Lane m p)) (x₀ : Movement g₀.spec)
    (v : OnlinePost.Trip x₀.view) (plan : Blueprint F.spec J.spec c t)
    (he : g₀.spec.delay+x₀.view.size ≤ J.spec.block)
    (q u : Thin.Choice (Fin p)) (z : Guard (Ending A x₀.view d n q u))
    (info : Conditions F.spec J.spec he z.spec (start c t) (argument t))
    (next : Locked z.spec.D.berth)

@[macro_inline] def feed :
    FF (z.spec.D.stretch z.spec.ref F.spec J.spec he z.spec.w) (start c t) (Main.stretchW m) := by
  let p₀ := OnlineLoop.adjustPlan F J plan (show c ≤ start c t by unfold start; omega)
  refine Main.execute (r:=z.spec.ref) (D:=z.spec.D) (w:=z.spec.w)
    v.crew next v.changed info.frames info.valid info.paid p₀ info.old he
    info.switched ?_ ?_
  · unfold start argument
    omega
  intro b
  exact Main.charge (r:=z.spec.ref.pull .fst) v.crew next b v.size v.acquired
    (info.old.pull EC.fst) (EC.fst.seq info.parcel) EC.snd p₀ (by unfold start argument;omega)

@[noinline,nospecialize] def fed (h : K → ℕ) (a : Storage A K) :=
  (feed F J g₀ x₀ v plan he q u z info next).run h a

@[noinline,nospecialize] def rows :
    FF (z.spec.D.stretch z.spec.ref F.spec J.spec he z.spec.w) (start c t) (Main.stretchW m) where
  run h a := fed F J g₀ x₀ v plan he q u z info next h a
  ok := (feed F J g₀ x₀ v plan he q u z info next).ok
  same := (feed F J g₀ x₀ v plan he q u z info next).same

end Settle

end Handover
end Rank2.UniformForest.Interior

