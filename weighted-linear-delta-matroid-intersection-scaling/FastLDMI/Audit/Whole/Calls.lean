import FastLDMI.Audit.Whole.Order

/-! # The public journal has exactly one scaling chain -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Program
open Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 300000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}


open Scaling.DigitSteps
variable {P : Program} {test : ZeroOracle z}
  {J : IntegerInput n x y K} {s : LDMI.Result n x y}

theorem body_order (h : IsSkew J) {l : P.Trace test n x y} (r : P.body test J s l) :
    ∃ k ≤ Scaling.horizon (64 * dim n x y) (maxWeight J),
      Whole.highlights l = .first :: rounds k := by
  letI := test.equality
  have pos : 0 < (P.pages K n x y).multiplier := by
    change 0 < (64 : ℕ)
    decide
  exact Whole.order_outer (P.pages K n x y) pos h r

theorem recorded_order (h : IsSkew J) {l : P.Journal test n x y}
    (r : P.recorded test J s l) :
    ∃ k ≤ Scaling.horizon (64 * dim n x y) (maxWeight J),
      Whole.highlights l.tape = .first :: rounds k := by
  obtain ⟨j,g,rfl⟩ := r
  have o := body_order h g
  exact o

/-- Every division instruction in the scaling language, as observed in
the complete public run, takes a bounded positive even operand. -/
theorem recorded_half (h : IsSkew J) {l : P.Journal test n x y}
    (r : P.recorded test J s l) {a : ℤ}
    (used : Whole.Event.scaling (.unit (.half a)) ∈ l.tape) :
    0 < a ∧ a.natAbs ≤ Scaling.Driver.Shield.width (64 * dim n x y) (maxWeight J) ∧
      a = a/2 + a/2 := by
  have h₀ : 0 < 64 * dim n x y := Nat.mul_pos (by decide) (dim_pos n x y)
  obtain ⟨k,hk,e⟩ := recorded_order h r
  have i : Scaling.DigitSteps.Event.half a ∈ Whole.highlights l.tape :=
    List.mem_filterMap.mpr ⟨_,used,rfl⟩
  rw [e] at i
  obtain ⟨j,t,rfl⟩ := halves_rounds (k:=k) (a:=a) (by simpa using i)
  exact ⟨Scaling.Driver.power_pos _,Scaling.Driver.Shield.power_width h₀ (Nat.le_trans t hk),
    by rw [Scaling.Driver.power_half,Scaling.Driver.power_next]⟩

end
end FastLDMI.Global.Program
