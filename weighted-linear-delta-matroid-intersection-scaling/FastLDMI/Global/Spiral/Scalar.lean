import FastLDMI.Global.Spiral.Rack

/-! # Scalar arithmetic and a checked bridge to numerical code -/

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


open Numeric.Machine

variable {X Y : Type} {f₀ : X → Y}

/-- Run the numerical instruction sequence. Both projections of the
call come from the same indexed program. -/
def execute (p : Prog f₀) (x : X) :=
  Pulse.invoke (MM.Result.mk (f₀ x) (p.time x))

theorem executed (p : Prog f₀) (x : X) :
    (execute p x).val = f₀ x ∧ (execute p x).time = 1+p.time x := ⟨rfl,rfl⟩

def multiply (x y : ℕ) := do
  let p ← Pulse.join x y
  execute (Prog.atom Machine.Atom.times) p

theorem multiply_val (x y : ℕ) : (multiply x y).val = x*y := by
  simp only [multiply,Pulse.bind_val,Pulse.join,(executed ..).1]

theorem multiply_time (x y : ℕ) : (multiply x y).time = 7 := by
  simp only [multiply,Pulse.bind_time,Pulse.join,(executed ..).2]
  rfl

end
end FastLDMI.Global.Spiral
