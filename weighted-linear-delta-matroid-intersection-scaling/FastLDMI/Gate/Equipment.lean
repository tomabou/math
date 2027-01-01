import FastLDMI.Gate.Device
import FastLDMI.Global.Concrete.Build

/-! # Installing a restriction only at the outer search -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Gate
open Global Global.Spiral
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2700
set_option maxRecDepth 4600
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [DecidableEq K] {m i N M D B n x y r u t A j b : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {q : Arithmetic ε} {f : ScaleFees}
    {data : Global.Label m i}

open Finder Cache.SizePlan

variable {z : Blueprint ε} {w : Bounds z} {s : Tied.Source K} {active : Bool}

def equipment (z : Blueprint ε) (B : ℕ) (h : Geometry m i N u data)
    (s : Tied.Source K) : Equipment m i K :=
  ⟨device z B h s,Gliding.Convoy.program z.q.kernels K m i N u data h,unitMotion z.q.kernels h⟩

theorem serves (w : Bounds z) (d : 0 < D) (l : LargeAbove w D B)
    (r : Prior (fees w B) K N) (h : Geometry m i N u data) :
    Installed (equipment z B h (source z.q d r)) (fees w B) data N u := by
  obtain ⟨a,b⟩ := w.move_ok K m i N u data h
  exact ⟨serve_device w d l r h,a,b,z.q.preserves h,z.q.unit h⟩

/-- The recursive procedure for smaller dimensions is unchanged. -/
def safeKit (p : Spiral.System) : Kit :=
  fun K _ _ m i N u data h => equipment p.plan p.threshold h
    (source p.plan.q p.positive (Concrete.verified p K N))

theorem kit_ok (p : Spiral.System) :
    (safeKit p).Valid (fees p.bounds p.threshold) :=
  fun K _ _ m i N u data h => serves p.bounds p.positive p.sufficient
    (Concrete.verified p K N) h

def protectedProgram (p : Spiral.System) : Global.Program :=
  Concrete.cleared (p.plan.q.program p.positive (safeKit p))

end
end FastLDMI.Gate
