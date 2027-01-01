import FastLDMI.Blocking.Pipe.Tier.ChordPrice

/-! # Deterministic restoration with a compact shared circuit -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift
open Scalar.Lite

set_option synthInstance.maxSize 2500

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K} {b : Plot d D K}
    {out : z.Log y.live}


theorem decoder_restores : Restores decoder where
  unique := decoder_unique
  complete := by
    intro d V W D K _ _ z y b out h s p v t
    exact ⟨recoverChart h s z y b,⟨h,s,rfl⟩,chart_bound h s p v t⟩

theorem exists_decoder : ∃ r, Restores r :=
  ⟨decoder,decoder_restores⟩

end BandInput.Swift

end
end FastLDMI.Blocking.Tree
