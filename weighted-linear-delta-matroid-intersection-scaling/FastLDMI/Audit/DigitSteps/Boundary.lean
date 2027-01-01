import FastLDMI.Audit.DigitSteps.Optimizer
import FastLDMI.Global.Concrete.Trace

/-! # An operational expansion at the public program boundary -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Reduction.Physical
open Envelope
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3000
set_option maxHeartbeats 850000
variable {K : Type} [Field K] [DecidableEq K] {n x y : ℕ}


/-- Projection of the physical run with the digit driver expanded.
The `Observed` field expresses facts about this very log. All costs outside
the driver are preserved, including the size padding and mask extraction. -/
def stepAudit (v : Backend n x y K) (J : IntegerInput n x y K) (c : Costs n x y)
    (s : LDMI.Result n x y) (t : ℕ) : Prop :=
  let N := v.multiplier * dim n x y
  let p := problem J
  ∃ z l, Scaling.DigitSteps.execute (Scaling.Driver.program (calls v)) (matrix p,N,c) z l ∧
    Scaling.DigitSteps.Observed N (maxWeight J) l ∧
    s = output J (decodeBits p z.1) ∧
    t = duration J (decodeBits p z.1) (elapsed p z.1 (22+(Scaling.DigitSteps.ticks l+1+1)+1))

theorem stepAudit_iff (v : Backend n x y K) (pos : 0 < v.multiplier)
    (J : IntegerInput n x y K) (c : Costs n x y)
    (hc : ∀ i, (c i).natAbs ≤ Scaling.sourceBound (dim n x y) (maxWeight J))
    (s : LDMI.Result n x y) (t : ℕ) :
    audit v J c s t ↔ stepAudit v J c s t := by
  have fit (i : I n x y) : (c i).natAbs ≤
      Scaling.sourceBound (v.multiplier * dim n x y) (maxWeight J) :=
    (hc i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ pos)) _)
  have a := Nat.mul_pos pos (dim_pos n x y)
  constructor
  · rintro ⟨z,u,r,h,b⟩
    obtain ⟨l,e,o,rfl⟩ := (Scaling.DigitSteps.checked_observed a fit).mp r
    exact ⟨z,l,e,o,h,b⟩
  rintro ⟨z,l,e,o,h,b⟩
  exact ⟨z,_,(Scaling.DigitSteps.checked_observed a fit).mpr ⟨l,e,o,rfl⟩,h,b⟩

end
end FastLDMI.Reduction.Physical

namespace FastLDMI.Global.Program
open Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3000
set_option maxHeartbeats 850000
variable {K : Type} [Field K] {n x y : ℕ} {z : K → Bool}

/-- The full setup and output wrappers, with scaling costs read from the
operation log of the data-producing computation. -/
def stepped (P : Program) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (c : Costs n x y) (s : LDMI.Result n x y) (t : ℕ) :=
  letI := test.equality
  ∃ k, stepAudit (P.pages K n x y) J c s k ∧
    t = (prepareDims P.degree n x y).ticks + 1 + k

/-- The integral table is the one dictated by the input. For every output
and elapsed time the public relation is equivalent to the operational one. -/
theorem weight_steps (P : Program) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (h : IsSkew J) :
    letI := test.equality
    ∃ c : Costs n x y, (∀ i, values (problem J) i = (c i : ℚ)) ∧
      ValidInput (matrix (problem J)) c (1 + dim n x y * maxWeight J) ∧
      ∀ s t, P.Physical test J s t ↔ P.stepped test J c s t := by
  letI := test.equality
  obtain ⟨c,e,v,g⟩ := weight_trace P test J h
  refine ⟨c,e,v,fun s t => (g s t).trans ?_⟩
  have pos : 0 < (P.pages K n x y).multiplier := by
    change 0 < (64 : ℕ)
    decide
  refine exists_congr fun k => ?_
  exact and_congr_left fun _ => stepAudit_iff _ pos J c v.bounded s k

end
end FastLDMI.Global.Program
