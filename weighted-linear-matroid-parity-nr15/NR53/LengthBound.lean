import NR53.CappedTrials
import NR53.CostTrials
import NR53.LengthChart

/-! Run one trial for each currently live single. Every answer within
the horizon is the minimum length consuming that particular single. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Len
open Finset Ordinary Front Skew Wedge Skew.Hubs
variable {F : Type} [Field F] [DecidableEq F] {x : Ordinary.State F}
  {a : Roster} {d b : ℕ}

/-! The scalar returned by a bounded search has a lower-bound
characterization, including its out-of-range sentinel b+1. -/
section

abbrev Floor (x : Ordinary.State F) (d : ℕ) :=
  Lower x.1.matrix (x.1.decode x.2.1) (singles x) d

abbrev Hit (x : Ordinary.State F) (d : ℕ) :=
  ∃ K T, Augment x.1.matrix (x.1.decode x.2.1) (singles x) K T ∧
    distance (x.1.decode x.2.1) K = d

variable (h : Valid x)
include h

end

end NR53.Len
