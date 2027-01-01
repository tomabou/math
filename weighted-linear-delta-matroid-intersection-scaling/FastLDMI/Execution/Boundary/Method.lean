import FastLDMI.Audit.CallTree.Origins

/-! # The typed procedures callable from an action's local computations -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 280000

variable {A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
variable {p : Bank m i K}

inductive Choice where
  | maximum | release | single | depthZero

/-- All nonlocal work below a local calculation is dispatched to one
of these procedures on typed data. The interpreter takes its procedures
from the selected machine. There is no cost argument. -/
inductive Method (m i : ℕ) (K : Type) : Type → Type where
  | mount (a : Matrix (Axes (Tips m i) (Fin i)) (Axes (Tips m i) (Fin i)) K × ((Axes (Tips m i) (Fin i)) → ℤ)) : Method m i K (Arbor.Store (Axes (Tips m i) (Fin i)) K)
  | grid (s : Entry.Seed m i K) (j : (Tips m i)) : Method m i K (Distance.MatrixD (Axes (Tips m i) (Fin i)) (Fin m))
  | pivot (a : Mat (Axes (Tips m i) (Fin i)) K) (s : Finset (Axes (Tips m i) (Fin i))) : Method m i K (Bool × Mat (Axes (Tips m i) (Fin i)) K)
  | update (l : Finset (Tips m i)) (u : Arbor.Store (Axes (Tips m i) (Fin i)) K) (w : Cargo (Tips m i) (Fin i) K) :
      Method m i K (Cargo (Tips m i) (Fin i) K)
  | probe (l : Finset (Tips m i)) (u : Arbor.Store (Axes (Tips m i) (Fin i)) K) : Method m i K Bool
  | search (k : Choice) (l : Finset (Tips m i)) (b : (Tips m i) → ℤ) (w : (Fin i) → ℤ) (f : Install.Snapshot (Tips m i) (Fin i) K) :
      Method m i K (Finset (Tips m i) × Install.Snapshot (Tips m i) (Fin i) K)
  | price (a : (Fin i) → ℤ) (x y : Archive m i K) : Method m i K (Archive m i K)

variable [Field K] [DecidableEq K]

def dispatch (p : Bank m i K) (k : Choice) (l : Finset T) (b : T → ℤ)
    (w : I → ℤ) (f : Install.Snapshot T I K) :=
  let c := p.cfg
  match k with
  | .maximum => Maximum.execute c.left c.right c.both c.pos c.fast c.threshold l b w f
  | .release =>
    Service.run c.left c.right c.both c.pos c.fast .dense c.both.len
      c.pick (Service.entire c.threshold) false l b w f
  | .single =>
    Service.run c.left c.right c.both c.pos c.fast .dense c.both.len
      (DTree.Admission.clean c).pick (Service.entire c.threshold) true l b w f
  | .depthZero =>
    Tier.Request.run c.left c.right c.both c.pos c.fast (Service.toDepth c.threshold 0)
      0 c.pick true l b w f

def run (p : Bank m i K) {A : Type} : Method m i K A → Pulse A
  | .mount x => Pulse.eval (Mount.Program.build K p.cfg.both) x
  | .grid s j => Spans.grid (Tier.Emit.ordinal m) p.cfg.both s j
  | .pivot a s => Pulse.invoke (Blocking.AxisPivot.run p.cfg.fast p.cfg.both a s)
  | .update l u w => p.high.update l u w
  | .probe l u => p.cfg.probe p.cfg.left p.cfg.right p.cfg.both l u
  | .search k l b w f => dispatch p k l b w f
  | .price a x y => Tail.charge p.cfg p.pricer a x y

end
end FastLDMI.Boundary
