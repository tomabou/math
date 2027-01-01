import FastLDMI.Invocation.Window
import FastLDMI.Invocation.Common

/-! # Correct operation at every finite observation bound -/

open LDMI
namespace FastLDMI.Invocation
open Global Global.Concrete UniformCost Blocking.Tree.BandInput
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 4500
set_option maxHeartbeats 500000
variable {ε : ℝ}

/-- All observations up to the cost t carry a genuine task derivation.
This property does not ask which branches were taken or how many calls
were made. It quantifies over every argument and every deterministic
task in the call interface. -/
theorem Adequate.mono {f : Resolver} {t H : ℕ} (u : Adequate f H) (h : t ≤ H) :
    Adequate f t := fun p d x b y i k => u p d x b y i (k.trans h)

variable {C : ℝ} {f : Resolver} {H : ℕ} {a : Algorithm f}
    {K : Type} [Field K] {z : K → Bool} {test : ZeroOracle z}
    {n x y : ℕ} {J : IntegerInput n x y K} {s : LDMI.Result n x y} {t : ℕ}

/-- The actual price returned by the compiler controls the entire
observable interval. No cost threshold is passed to that compiler. -/
theorem observed (w : Fixed (program f a) ε C) (q : Adequate f H) (h : IsSkew J)
    (v : C * (inputSize n x y : ℝ)^(5/2+ε) * Real.log (2 + (maxWeight J : ℝ)) ≤ (H : ℝ))
    (e : (program f a).Physical test J s t) : t ≤ H ∧ Adequate f t := by
  obtain ⟨_,g⟩ := w K z test n x y J h
  have u : t ≤ H := Nat.cast_le.mp ((g s t e).2.trans v)
  exact ⟨u,q.mono u⟩

theorem uniform_observations (hε : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, 0 < C ∧ Fixed (compiled a) ε C ∧
      ∀ H : ℕ, ∃ (f : Resolver) (b : Algorithm f),
        text b = listing a ∧ Adequate f H ∧ Fixed (program f b) ε C := by
  obtain ⟨a,c,p,g,u⟩ := shared hε
  refine ⟨a,c,p,g,?_⟩
  intro H
  obtain ⟨f,q⟩ := adequate_exists H
  obtain ⟨b,⟨e,w⟩,_⟩ := u f
  exact ⟨f,b,e,q,w⟩

end
end FastLDMI.Invocation
