import FastLDMI.Execution.ScalarBound.Pass
import FastLDMI.Audit.Whole.Equivalence

/-! # No choice of the integer table is left at the public boundary -/

open LDMI
namespace FastLDMI.Scaling.ScalarBound
open DigitSteps Driver Driver.Shield Envelope Reduction Reduction.Physical Whole
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 280000

variable {K : Type} [Field K] {n x y W b : Nat}

variable [DecidableEq K]

theorem outer_range (v : Backend n x y K) (pos : 0 < v.multiplier)
    {J : IntegerInput n x y K} (h : IsSkew J)
    {s : LDMI.Result n x y} {l : Tape (calls v)} (r : outer v J s l) :
    protects (limit (v.multiplier * dim n x y) (maxWeight J)) l := by
  unfold outer at r
  obtain ⟨a,z,i,_,t,f,_,_,rfl⟩ := r
  rw [(LDMI.Code.limits t).1] at f
  exact (pass_range v pos (valid h) f).join _ _

end

end FastLDMI.Scaling.ScalarBound

