import NR53.AdaptWork
import NR53.TierPotential

/-! A proof-only common upper scale for all calls. Programs still choose their own computable scale from the current numbers of rows. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Interval
open Finset
open scoped symmDiff
variable {u v m n N k : ℕ}
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
open Ordinary Rack Loom
variable [DecidableEq F]
variable {x : Request F}

theorem rate_mono (e : 0 < δ) (j : u ≤ v) (q : n ≤ N) :
    rate δ u n ≤ rate δ v N := by
  have a := logFactor_mono q
  unfold rate Route.multiplier
  gcongr

end NR53.Interval
