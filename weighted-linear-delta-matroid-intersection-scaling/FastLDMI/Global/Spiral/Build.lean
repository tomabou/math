import FastLDMI.Global.Spiral.Assemble

/-! # A single well-founded recursive procedure -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Spiral
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N M D B n x y r u t A j b : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {q : Arithmetic ε} {f : ScaleFees}
    {data : Label m i}

open Finder Cache.SizePlan

variable {z : Blueprint ε} {w : Bounds z} {s : Tied.Source K} {active : Bool}


/-- Only `invoke` uses the recursive argument. It can apply this argument
only at a dimension strictly smaller than the caller's. -/
def step (w : Bounds z) (d : 0 < D) (l : LargeAbove w D B)
    (K : Type) [Field K] [DecidableEq K] (N : ℕ)
    (r : Prior (fees w B) K N) : AtSize (fees w B) K N :=
  fun _ _ _ _ h => ⟨z.equipment B h (source z.q d r),installed w d l r h⟩

/-- This is recursion on the public dimension. The oracle passed to the
step is the recursive function itself. No table of smaller solutions,
time bounds or subproblem answers is initialized or consulted. -/
def build (w : Bounds z) (d : 0 < D) (l : LargeAbove w D B)
    (K : Type) [Field K] [DecidableEq K] (N : ℕ) : AtSize (fees w B) K N :=
  Nat.strongRecOn (motive:=AtSize (fees w B) K) N (step w d l K)

def kit (w : Bounds z) (d : 0 < D) (l : LargeAbove w D B) : Kit :=
  fun K _ _ m i N u data h => (build w d l K N m i u data h).1

theorem kit_valid (w : Bounds z) (d : 0 < D) (l : LargeAbove w D B) :
    (kit w d l).Valid (fees w B) :=
  fun K _ _ m i N u data h => (build w d l K N m i u data h).2

end
end FastLDMI.Global.Spiral
