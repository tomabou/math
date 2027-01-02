import NR53.RivalPeriod
import NR53.TierTrace

/-! Convert a stage with any number of observation-free periods into a
bound using just the price tree and the numerical prefix. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Interval
open Finset
open scoped symmDiff
variable {r p h u B L k q m N : ℕ} {P : Type} [DecidableEq P]
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
  {K : Selection p}
open Ordinary Rack Loom
variable [DecidableEq F]
open Snapshot
variable {e : ℕ} {A : Mat F r p} {c : Fin p → ℤ} {X Y Z : Snapshot r p e}
  {b d : Counts} {x y : List (Request F)}
namespace Restarting

/-! A period at fixed prices stops just after the possible observation.
It may contain a whole sequence of intermediate cutoff returns. Its
weighted transitions are simultaneous numerical certificates. -/
section

def after (X : Snapshot r p e) (K : Selection p) (T : Selection r) :=
  {X with chosen := K,live := T}

def seen (X : Snapshot r p e) (E : Selection p) (B : ℕ) :=
  {X with marks := repair X.chosen X.marks E B}

def count (X : Snapshot r p e) (E : Selection p) (B : ℕ) : Counts :=
  let Z := repair X.chosen X.marks E B
  ⟨0,0,(Z \ X.marks).card,(X.marks \ Z).card,0⟩

omit [DecidableEq F] in
theorem watch (z : X.valid A c) (E : Selection p) (B : ℕ) :
    Prefix A c X (seen X E B) (count X E B) := by
  unfold seen count repair
  split
  · simpa only [Counts.zero,Counts.append,zero_add] using (Prefix.start z).more (.watch E)
  · simp only [sdiff_self]
    exact Prefix.start z

variable {t : ℕ}

end

end Restarting

end NR53.Interval
