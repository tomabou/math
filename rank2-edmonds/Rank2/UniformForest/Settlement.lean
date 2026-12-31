import Rank2.UniformForest.SettleFeed
import Rank2.UniformForest.SettleMeter
import Rank2.OnlineLoop.TotalCost
import Rank2.UniformForest.RangeCost

/-! One full post-movement execution. The physical state passes either
a restart berth or an updated row and column directory to the next
iteration. The old, unbounded descriptions never enter runtime. -/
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

set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

open Handover Handover.Settle

@[noinline,nospecialize] def settlement
    (d m n p c t N : ℕ) (f : Guard Rates) (j : Guard (Design m n p)) (g : Guard (Lane m p))
    (v : Resident g.spec) (x : Movement g.spec) (plan : Blueprint f.spec j.spec c t)
    (hn : 1048576*(limit (m+1)+c+t+1) ≤ N) :
    Proceed d x.view f.spec j.spec (64*c+1024*t+1048576) (16*t+1024) N
      (1048576000*(m+1)*(limit (m+1))^3 + 1048576*(t+1)) := by
  intro A he q u z info
  let y := OnlinePost.prepare v x
  let w := regain info.berth info.berthOK
  let b := rows f j g x y plan he q u z info w.val
  let r := combined f j g x y plan he q u z info w.val hn b
  let grouped := GF.charge w (regain_ok info.berth info.berthOK) r
  -- The ambient row dictionaries and two subtype masks are built at
  -- most once each, including the guarded overflow branch. The explicit
  -- range bounds are in PhysicalCost.movement and PhysicalCost.mask.
  let booked := GF.charge (b:=4096*(m+1))
    (.step () (4096*(m+1))) ⟨le_rfl,rfl⟩ grouped
  exact booked.mono le_rfl (totalReserve m t)

example : OnlineLoop.Settles := settlement

end Rank2.UniformForest.Interior

