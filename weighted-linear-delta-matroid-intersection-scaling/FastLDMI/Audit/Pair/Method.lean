import FastLDMI.Execution.Boundary.Method
import FastLDMI.Audit.MatrixLoops.Compact

/-! # The pivot instruction invokes the explicit counter implementation -/

open LDMI
namespace FastLDMI
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
open Blocking.Emit Blocking.AxisPivot
noncomputable section
namespace Pairing
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 280000

variable {U K : Type} [Field K] [DecidableEq K] {i m : ℕ} {z : K → Bool}

def axisWith [DecidableEq U] [Fintype U] (z : K → Bool)
    (g : MM.Kernels) (d : Axis U) (A : Mat U K) (s : Finset U) :
    MM.Result (Bool × Mat U K) :=
  let e := axisCode d
  let x := packRun e.value A
  let b := markRun e.value s
  let a := Audit.MatrixLoops.pivot z g.wide g.menu b.value x.value
  let y := write d e.value a.value.2
  ⟨(a.value.1,y.value),1+e.cost+2+x.cost+2+b.cost+2+4+a.cost+1+3+y.cost+1+2⟩

theorem axisWith_eq [DecidableEq U] [Fintype U] (h : ZeroOracle z)
    (g : MM.Kernels) (d : Axis U) (A : Mat U K) (s : Finset U) :
    axisWith z g d A s = Blocking.AxisPivot.run g d A s := by
  simp only [axisWith,Blocking.AxisPivot.run,Audit.MatrixLoops.compressed_exact h]

local notation "V" => Axes (Tips m i) (Fin i)

theorem pivot_time (h : ZeroOracle z) (p : Bank m i K) (a : Mat V K) (s : Finset V) :
    let r := Boundary.run p (.pivot a s)
    let v := axisWith z p.cfg.fast p.cfg.both a s
    r.val = v.value ∧ r.time = 1 + v.cost := by
  dsimp only
  rw [axisWith_eq h]
  exact ⟨rfl,rfl⟩

end Pairing
end
end FastLDMI
