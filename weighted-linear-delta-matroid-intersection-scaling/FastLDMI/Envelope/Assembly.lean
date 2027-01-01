import FastLDMI.Envelope.Storage
import FastLDMI.Envelope.Profile

namespace FastLDMI.Envelope
open Scaling Numeric Numeric.Dispatch Reduction Reduction.Physical
noncomputable section

variable {n d x y m u α M f b e q N W r k : ℕ} {ε δ A : ℝ}

/-! # Uniform transfer over fields and sizes

The zero test supplies the only equality used on the field. Program
selection takes place before reading either matrix, twist, or weight.
The guarantee is pointwise, including the empty public ground set.
-/

open LDMI (ZeroOracle Result inputSize)
set_option synthInstance.maxSize 1900
set_option maxHeartbeats 1200000

abbrev Family : Type 1 :=
  (K : Type) → [Field K] → [DecidableEq K] → (n x y : ℕ) → Backend n x y K

namespace Family

def Certified (P : Family) (r : ℕ) (A δ : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (n x y : ℕ), (P K n x y).Ready r A δ

def Exec (P : Family) {K : Type} [Field K] {z : K → Bool} (test : ZeroOracle z)
    (J : IntegerInput n x y K) (s : Result n x y) (t : ℕ) : Prop :=
  letI := test.equality
  Reduction.Exec (P K n x y).task J s t

theorem Certified.solve {P : Family} (c : Certified P r A δ) (a : 0 < A)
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
