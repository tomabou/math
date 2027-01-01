import FastLDMI.Global.Concrete.Expose
import FastLDMI.Global.Raw.Controller

/-! # Digit and halving invariants of the full execution -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Program
open Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3000
set_option maxHeartbeats 850000
variable {K : Type} [Field K] {n x y : ℕ} {z : K → Bool}

/-- Reading assertion on the same run as `Physical`. No oracle for the
maximum of the weights occurs in the program. The bound `maxWeight J`
only figures in the propositions checked against that run. -/
def expanded (P : Program) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (c : Costs n x y) (s : LDMI.Result n x y) (t : ℕ) :=
  letI := test.equality
  ∃ k, audit (P.pages K n x y) J c s k ∧
    t = (prepareDims P.degree n x y).ticks + 1 + k

/-- A single actual table of completed signed integers works in the
clock-preserving expansion for all outputs and elapsed times. Every
digit refinement in the expansion includes exact divisibility by two,
a separate prefix and residue per slot, and a polynomial bound on each
of these scalar values. -/
theorem weight_trace (P : Program) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (h : IsSkew J) :
    letI := test.equality
    ∃ c : Costs n x y, (∀ i, values (problem J) i = (c i : ℚ)) ∧
      ValidInput (matrix (problem J)) c (1 + dim n x y * maxWeight J) ∧
      ∀ s t, P.Physical test J s t ↔ P.expanded test J c s t := by
  letI := test.equality
  obtain ⟨c,e,v⟩ := guaranteed (valid h)
  refine ⟨c,e,v,fun s t => ?_⟩
  have pos : 0 < (P.pages K n x y).multiplier := by
    change 0 < (64 : ℕ)
    decide
  refine exists_congr fun k => ?_
  exact and_congr_left fun _ => audit_iff (P.pages K n x y) pos J c e v.bounded s k

end
end FastLDMI.Global.Program
