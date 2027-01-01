import FastLDMI.Main
import FastLDMI.Labels

/-!
# Arbitrary labels with explicit storage indices

The program operates on the supplied matrices and bit tables. The
external names simply specify the contents of the cells. No sorting of
names or computation of a bijection is presumed.
-/

open LDMI
namespace FastLDMI
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 200000

/-- A dimension-independent program also works for any choice of finite
labels for the rows and columns. The `lift` relation retains the complete
execution record of the very same array implementation. -/
theorem named_intersection (ε : ℝ) (hε : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (V X Y : Type*) (n x y : ℕ) (e : Labels.Indexing n x y V X Y)
      (J : Labels.IntegerInput V X Y K) (A : IntegerInput n x y K),
      e.Stores J A → Labels.IsSkew J →
      (∃! o : Labels.Result V X Y × ExecutionLog a test n x y,
        e.lift (Evaluates a test A) o.1 o.2) ∧
      ∀ s r, e.lift (Evaluates a test A) s r →
        Labels.IntegerSpec J s ∧ r.Accounted A ∧
        (r.cost : ℝ) ≤ C * (Labels.inputSize V X Y : ℝ) ^ ((5 : ℝ) / 2 + ε) *
          Real.log (2 + (Labels.maxWeight J : ℝ)) := by
  obtain ⟨a,C,hC,_,g⟩ := weighted_linear_delta_matroid_intersection ε hε
  refine ⟨a,C,hC,?_⟩
  intro K _ z test V X Y n x y e J A d h
  refine e.transfer_stored (R:=Evaluates a test A)
    (P:=fun N W r => r.Accounted A ∧
      (r.cost : ℝ) ≤ C * (N : ℝ) ^ ((5 : ℝ) / 2 + ε) * Real.log (2 + (W : ℝ))) d h ?_
  intro u
  obtain ⟨p,_,_,_,_,_,b⟩ := g K z test n x y A u
  exact ⟨p,b⟩

end
end FastLDMI
