import FastLDMI.Global.Legal.Transfer
import FastLDMI.Envelope.Assembly

/-! # Uniform transfer via the driver with exact operation domains -/

namespace FastLDMI.Envelope
open Scaling Numeric Numeric.Dispatch Reduction Reduction.Physical
open LDMI (ZeroOracle Result inputSize)
noncomputable section

variable {n x y r : ℕ} {ε δ A : ℝ}

set_option synthInstance.maxSize 1900
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] [DecidableEq K]

namespace Backend

def Runs (v : Backend n x y K) (r : ℕ) (A δ : ℝ) : Prop :=
  ∃ P p α b e q f u, v.storage.Licensed v.engine P p α b e q ∧
    0 < v.multiplier ∧ v.engine.n = v.multiplier * dim n x y ∧
    Rate v.engine.data.M v.engine.Q p f ∧
    Rates v.engine.n v.engine.data.M f (7*α) b e q u ∧ Profile u v.engine.n r A δ

theorem Runs.correct {v : Backend n x y K} (s : v.Runs r A δ)
    (gap : 2*δ < ε) {J : IntegerInput n x y K} (hj : IsSkew J) :
    Guaranteed v.task J (constant r A δ ε) ε := by
  obtain ⟨_,_,_,_,_,_,_,_,h,t,d,i,a,b⟩ := s
  obtain ⟨z,k⟩ := licensed h v.height v.small t d i hj
  refine ⟨z,?_⟩
  intro i j x
  obtain ⟨o,l⟩ := k i j x
  exact ⟨o,(Nat.cast_le.mpr l).trans (standard a b gap t v.small d _)⟩

end Backend

namespace Family

def Realized (P : Family) (r : ℕ) (A δ : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (n x y : ℕ), (P K n x y).Runs r A δ

theorem Realized.solve {P : Family} (c : Realized P r A δ) (a : 0 < A)
    (gap : 2*δ < ε) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
        (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
        (∃! o : Result n x y × ℕ, Exec P test J o.1 o.2) ∧
          ∀ s t, Exec P test J s t →
            IntegerSpec J s ∧ (t:ℝ) ≤ D * (inputSize n x y:ℝ)^(5/2+ε) *
              Real.log (2 + (maxWeight J:ℝ)) := by
  refine ⟨constant r A δ ε,constant_pos r a gap,?_⟩
  intro K _ z test n x y J h
  letI := test.equality
  exact (c K n x y).correct gap h


end Family

end
end FastLDMI.Envelope
