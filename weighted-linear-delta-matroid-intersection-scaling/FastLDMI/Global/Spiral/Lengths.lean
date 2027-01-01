import FastLDMI.Global.Spiral.Threshold

/-! # Computing the cache extension and price scales from the public sizes -/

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


def axesLength (m i : ℕ) := do
  let pairs ← Pulse.plus i i
  let ends ← Pulse.plus m m
  let t ← Pulse.plus ends pairs
  Pulse.plus t pairs

theorem axes_val (m i : ℕ) : (axesLength m i).val = (both m i).len := by
  rw [Axis.length_eq]
  simp only [axesLength,Pulse.bind_val,Pulse.plus,Point,Axes,Term,Fintype.card_fin,
    Fintype.card_sum,Numeric.Entry.Code.width]

theorem axes_time (m i : ℕ) : (axesLength m i).time = 15 := rfl

def columns (v γ : ℕ) := do
  let l ← Depot.log v
  let w ← Pulse.plus γ γ
  let t ← multiply l w
  multiply v t

theorem columns_val (m i γ : ℕ) :
    (columns (both m i).len γ).val = (Depot.entries (both m i) γ).length := by
  simp only [columns,Pulse.bind_val,Depot.log_val,Pulse.plus,multiply_val,Depot.entries,
    Depot.register_length,two_mul]
  rfl

theorem columns_time (v γ : ℕ) : (columns v γ).time ≤ 34+v*24 := by
  simp only [columns,Pulse.bind_time,Pulse.plus,multiply_time]
  have := Depot.log_le v;omega

def expand (b r γ : ℕ) := do
  let x ← Pulse.plus γ 1
  let y ← Pulse.plus x x
  let z ← multiply b y
  let a ← Pulse.plus 10 r
  Pulse.plus a z

theorem expand_val (b r γ : ℕ) :
    (expand b r γ).val = 10+r+b*(2*(γ+1)) := by
  simp only [expand,Pulse.bind_val,Pulse.plus,multiply_val,two_mul]

theorem expand_time (b r γ : ℕ) : (expand b r γ).time ≤ 23 := by
  simp only [expand,Pulse.bind_time,Pulse.plus,multiply_time]
  decide

end
end FastLDMI.Global.Spiral
