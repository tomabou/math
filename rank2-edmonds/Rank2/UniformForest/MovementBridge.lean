import Rank2.UniformForest.MovementControl
import Rank2.Forest.PassRun
import Rank2.OnlineDelay.Append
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

open OnlineAssets OnlineSecant Inspect Meso Meso.Delay
namespace Movement
variable {N : ℕ} {o : Report s.Y} {e : Departure s} {Y₀ : Code A (Point m)}

def probe (n p : ℕ) (σ : Fin k ↪ Fin m) :
    EC (Meso.Cache.probe n p σ) 4096 4 := by
  refine EC.tab (fun i => EC.tab (a:=0) (fun l => ?_) (by decide))
    (by rw [show Listing.fee (Line m) = 3 from rfl];decide)
  refine EC.add (a:=0) ?_ (EC.fixedSum (a:=0) ?_
    (by rw [show Listing.fee (Line k) = 3 from rfl];decide))
  · emit_ec
  · intro j
    emit_ec

end Movement
end Rank2.UniformForest.Interior
