import NR53.RepriceBasis

/-! Obtain the physical query from a single matrix with two
columns per pair. No basis oracle is an input to this code. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reprice
open Finset Matrix Skew Skew.Hubs Wedge Front Ordinary
variable {F : Type} [Field F] [DecidableEq F] {x : Input F} {v : Mem Bool} {a : Roster}

def current (x : Input F) (v : Mem Bool) : Ordinary.State F := (x,v,fun _ => false)

omit [Field F] [DecidableEq F] in
theorem no_units (x : Input F) (v : Mem Bool) : singles (current x v) = ∅ := by
  ext j; simp [singles,current];rfl

omit [DecidableEq F] in
theorem current_valid (e : CompletePairs x.matrix (x.decode v)) :
    Valid (current x v) := by
  rw [Valid,no_units]
  exact full_iff_pairs.mpr e

abbrev Sorted (x : Input F) (v : Mem Bool) :=
  FullOrder (x.decode v) x.rows (roster (current x v))

omit [DecidableEq F] in
theorem sorted (e : CompletePairs x.matrix (x.decode v)) :
    Nonempty (Sorted x v) := by
  have y := (current_valid e).order
  rw [no_units] at y
  exact y

variable (o : Sorted x v)

end NR53.Reprice
