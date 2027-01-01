import FastLDMI.Audit.Matoya.Driver

/-!
# Exact erasure to the controller

This is the only direction in which the original `Whole.payload`
appears. At a delivered slot it is the identity by
`Whole.payload_rational`. No such instruction is used by `Driver`.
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

variable {r : Bundle v}
open Whole

theorem Driver.erase (e : ZeroOracle z) (h : Driver z v J r) :
    outer v J r.output.value r.tape := by
  have a := h.first.erase e
  have b := h.second.erase e
  have c := h.third.erase e
  have d := h.last.erase e
  rw [h.launch] at b
  rw [Bundle.tape,h.launch]
  let i := join r.input.erase.trace (inner r.digits) r.choice.erase.trace
  let j := inner (embed (calls v) (unit r.saved.value.2).log ++ [.unit .pass]) ++ i
  refine ⟨(frontView r.saved).erase,r.choice.value,j,r.output.erase,a,?_,d,rfl,rfl⟩
  refine ⟨i,?_,rfl⟩
  refine ⟨(preparedView r.input).erase,r.mask,inner r.digits,r.choice.erase,b,?_,c,rfl,rfl⟩
  change script (reservedScript v) (payload (Reduction.Signed.rational r.input.value.2))
    r.mask (inner r.digits)
  rw [payload_rational]
  exact ⟨r.digits,h.solve,rfl⟩

theorem Driver.conditions (e : ZeroOracle z) (a : IsSkew J) (h : Driver z v J r) :
    (asRat r.saved.value.1).Good ∧
    parityView r.saved.value.2 = supply (asRat r.saved.value.1) ∧
    Valid (parityView r.saved.value.2) (maxWeight J) ∧
    r.input.value.2.1 = matrix (parityView r.saved.value.2) ∧
    r.input.value.2.2.1 = dim n x y ∧
    ValidInput r.input.value.2.1 r.input.value.2.2.2 (1 + dim n x y * maxWeight J) := by
  obtain ⟨g,m,q⟩ := ready e a h.first
  refine ⟨g,m,q,?_⟩
  have b := h.second.erase e
  have u : r.one.value = ((1 : ℤ),r.saved.value.2) :=
    h.launch ▸ (eval_spec (Reduction.Signed.one _) r.saved.value.2).1
  rw [u] at b
  simp only [Int.cast_one] at b
  have t := (prep_slots q b).2
  simp only [Report.erase,preparedView,payload_rational] at t
  exact t

end
end FastLDMI.Audit.Matoya
