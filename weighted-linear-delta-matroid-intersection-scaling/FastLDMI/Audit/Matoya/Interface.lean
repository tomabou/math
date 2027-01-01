import FastLDMI.Audit.Matoya.Agreement

/-!
# The actual hypotheses for Matoya's reduction and answer theorem

The supplied matrices are only skew. They become good alternating
instances before calling Matoya's reduction. At the next call the
solver sees the measured dimension, the padded matrix, and signed
costs. Finally the frame and the private extension used for decoding
are those retained in this execution.
-/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

open Reduction Reduction.Physical
set_option maxRecDepth 3700
variable {n x y W : ℕ}

open Envelope Scaling.DigitSteps
noncomputable section
variable [Field K] [DecidableEq K] {J : IntegerInput n x y K} {z : K → Bool}
variable {v : Backend n x y K}

open Padding.Edit
variable {r : Bundle v}

/-- Equality of interpretations, never an array comparison. -/
structure Interface (J : IntegerInput n x y K) (r : Bundle v) : Prop where
  saved : r.saved.value.1 = Skew.augment J
  good : (asRat r.saved.value.1).Good
  instanceEq : parityView r.saved.value.2 = problem J
  valid : Valid (parityView r.saved.value.2) (maxWeight J)
  retained : r.input.value.1 = r.saved.value.2.f
  actual : r.input.value.2.1 = matrix (parityView r.saved.value.2)
  size : r.input.value.2.2.1 = dim n x y
  prices : ∀ i, values (parityView r.saved.value.2) i = (r.input.value.2.2.2 i : ℚ)
  permitted : ValidInput r.input.value.2.1 r.input.value.2.2.2 (1 + dim n x y * maxWeight J)
  selection : r.choice.value = decodeBits (parityView r.saved.value.2) r.mask
  answer : r.output.value = Reduction.answer (asRat r.saved.value.1) r.choice.value

theorem Driver.interface (e : ZeroOracle z) (a : IsSkew J) (h : Driver z v J r) :
    Interface J r := by
  obtain ⟨g,_,q,m,d,t⟩ := h.conditions e a
  have first := (Code.limits (h.first.erase e)).1
  have b := h.second.erase e
  have u : r.one.value = ((1 : ℤ),r.saved.value.2) :=
    h.launch ▸ (eval_spec (Reduction.Signed.one _) r.saved.value.2).1
  rw [u] at b
  simp only [Int.cast_one] at b
  have f := (Code.limits b).1
  have keep : r.input.value.1 = r.saved.value.2.f := congrArg Prod.fst f
  refine ⟨input_injective (congrArg Prod.fst first),g,congrArg Prod.snd first,
    q,keep,m,d,?_,t,?_,(Code.limits (h.last.erase e)).1⟩
  · intro i
    have p := congrArg (fun s => s.2.2.2) f
    exact congrFun p.symm i
  · have c := (Code.limits (h.third.erase e)).1
    simp only [keep] at c
    exact c

/-- The remaining optimization obligation is exactly the optimum
for the matrix, integer weights, and output bits of this same run.
There is no assumption about the original input's feasibility. -/
theorem Interface.transfer (a : IsSkew J) (w : Interface J r)
    (m : Scaling.Minimum (Complete r.input.value.2.1) r.input.value.2.2.2
      (Shape.mask r.mask)) :
    (parityView r.saved.value.2).Spec r.choice.value ∧ IntegerSpec J r.output.value := by
  have t := Reduction.Signed.optimal w.prices m
  rw [w.actual] at t
  have s := decoded w.valid t
  rw [← w.selection] at s
  refine ⟨s,?_⟩
  rw [w.instanceEq] at s
  rw [w.answer,w.saved,expanded]
  exact Reduction.recover a s

end
end FastLDMI.Audit.Matoya
