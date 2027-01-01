import FastLDMI.Main

/-!
# Bit length of the prices in the public numerical dispatcher

The bound depends only on the dimensions, the largest weight, and the
two constants in the runtime estimate. Exponentials, sums of absolute
values and bit lengths in the proof are not operations of the algorithm.
-/

open LDMI
namespace FastLDMI.Audit.Mass
open Global.Concrete
noncomputable section

set_option synthInstance.maxSize 2700
set_option maxRecDepth 3900
set_option maxHeartbeats 350000

theorem input_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × ExecutionLog a test n x y, Evaluates a test J o.1 o.2) ∧
      ∀ s r, Evaluates a test J s r →
        IntegerSpec J s ∧
        (r.cost : ℝ) ≤ C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
          Real.log (2 + (maxWeight J : ℝ)) ∧
        fixed J r (allowance C ε (n+x+y+1) (maxWeight J)) := by
  obtain ⟨a,C,pos,_,g⟩ := weighted_linear_delta_matroid_intersection ε hε
  refine ⟨a,C,pos,?_⟩
  intro K _ z test n x y J h
  obtain ⟨one,_,_,_,_,meter,valid⟩ := g K z test n x y J h
  refine ⟨one,?_⟩
  intro s r e
  obtain ⟨spec,_,b⟩ := valid s r e
  exact ⟨spec,b,(meter s r e).1⟩

end
end FastLDMI.Audit.Mass
