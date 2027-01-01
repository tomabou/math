import FastLDMI.Global.Spiral.Stage

/-! # Charging the public dimension and setup pass in each recursive call -/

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


open Numeric.Machine

def metric (i : ℕ) := (rows i,size i)

def layout : Prog metric :=
  let x := Machine.Prog.copy (A:=ℕ)
  let m := ((Prog.low 2).times x).plus (Prog.low 2)
  let N := (Prog.low 64).times (((Prog.low 4).times x).plus (Prog.low 1))
  m.pair N

theorem layout_bound : layout.bound ≤ 50 := by decide

def prepare (D i : ℕ) : Value Margin.Settings :=
  let d := Dispatch.eval layout i
  let n := d.out.2
  let s := Dispatch.eval (Margin.setup n D 300) n
  ⟨s.out,d.ticks+2+s.ticks+1⟩

end
end FastLDMI.Global.Spiral
