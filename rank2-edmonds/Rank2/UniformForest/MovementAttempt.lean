import Rank2.UniformForest.MovementCollect
import Rank2.OnlineSchedule.Blueprint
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

open OnlineSchedule
structure Enough (m a t w c N : ℕ) : Prop where
  scans : 2*Inspect.required t (1+a+1)+(1+a+1+1)+w+540 ≤ c
  tree : 2*limit m+8 ≤ c
  localFee : trialCost m a t+6 ≤ c
  batch : Budget c (rate a t+64+2+2+4) (Rates.fuel m) (Rates.fuel m) N

variable (g : Guard (Survey A d m n p))
    (v : Protect.Files g.spec.lane)
    (program : Program g.spec.X c t)
    (plan : Blueprint g.spec.f g.spec.j c t)
    (x : Inspect.Files g.spec.files c a)
    (y : OnlineDelay.Access g.spec.handler c t)
    (b₀ : Background g.spec.lane)
    (o₀ : Report g.spec.lane.Y)
    (u : Lists v.known.layout o₀)
    (hb : Budget c (rate a t+64+2+2+4) (Rates.fuel m) (Rates.fuel m) N)

abbrev attemptFee (m t a : ℕ) :=
  1 + departFee m t (rate a t) + 2 + (nav (1+a+1) t+2+1)+1

@[macro_inline] def attempt :
    FF' (Outcome.attempt g.spec.j g.spec.X g.spec.files g.spec.handler o₀.view)
      Decision.view N (attemptFee m t a) := by
  have hc := hb.localFee
  have hf := hb.stages
  have ha : a+1 ≤ rate a t := by unfold rate Inspect.Files.size; omega
  refine (control g v program (x.grid.up (Nat.le_of_succ_le ha)) (depot x y
    (by change rate a t+1 ≤ c; omega)) o₀ u hb).retain.bind ?_
  intro i
  exact (collect (x.pull EC.fst) y i b₀.depth b₀.held EC.snd (by omega)).mono (by omega) le_rfl

end Movement
end Rank2.UniformForest.Interior
