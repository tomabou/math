import FastLDMI.Global.Spiral.Factor

/-! # Comparing the dimension to the fixed finite-case threshold -/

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


/-- The threshold may be large, so compile the test into a fixed
sequence of decrement-and-branch instructions with early return.
This never costs more than a linear scan of the public dimension. -/
def above : ℕ → ℕ → Pulse Bool
  | 0,n => Pulse.lt 0 n
  | b+1,n => do
    let good ← Pulse.lt 0 n
    Pulse.test good (fun _ => do
      let l ← Pulse.minus n 1
      above b l)
      (fun _ => Pulse.ref false)

theorem above_val (B n : ℕ) : (above B n).val = decide (B < n) := by
  induction B generalizing n with
  | zero => rfl
  | succ b ih =>
    simp only [above,Pulse.bind_val,Pulse.lt,Pulse.test_val,Pulse.minus,Pulse.ref_val,ih,
      decide_eq_true_eq]
    split
    · rw [decide_eq_decide];omega
    · exact (decide_eq_false (by omega : ¬b+1<n)).symm

theorem above_time (B n : ℕ) : (above B n).time ≤ 8+12*n := by
  induction B generalizing n with
  | zero => change 3 ≤ _;omega
  | succ b ih =>
    simp only [above,Pulse.bind_time,Pulse.bind_val,Pulse.lt,Pulse.test_time,Pulse.minus,
      Pulse.ref_time,decide_eq_true_eq]
    have t := ih (n-1)
    split <;> omega

def depth (b : ℕ) := do
  let x ← multiply 100 100
  let y ← multiply x 100
  multiply y b

theorem depth_val (b : ℕ) : (depth b).val = 1000000*b := by
  simp only [depth,Pulse.bind_val,multiply_val]

theorem depth_time (b : ℕ) : (depth b).time = 23 := by
  simp only [depth,Pulse.bind_time,multiply_time]

def width (a : Bool) (n : ℕ) :=
  Pulse.test a (fun _ => multiply 4 n) (fun _ => do
    let x ← multiply 4 n
    let y ← multiply x x
    let z ← multiply y y
    multiply z y)

theorem width_val (a : Bool) (n : ℕ) :
    (width a n).val = Platter.pad a n*n := by
  cases a <;> simp only [width,Pulse.test_val,Pulse.bind_val,Bool.false_eq_true,if_false,
    if_true,multiply_val,Platter.pad] <;> ring

theorem width_time (a : Bool) (n : ℕ) : (width a n).time ≤ 33 := by
  cases a <;> simp only [width,Pulse.test_time,Pulse.bind_time,Bool.false_eq_true,if_false,
    if_true,multiply_time] <;> decide

end
end FastLDMI.Global.Spiral
