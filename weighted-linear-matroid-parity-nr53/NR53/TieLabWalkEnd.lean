import NR53.TieLabWalkPrefix
import NR53.TieLabWalkIdle

/-! Every bounded execution reaches an empty live set. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

open Period.Stock
variable {r n m t h j l : ℕ} {b f : NR53.Counts}
variable (v : Node x c u N) (e : Guard.Kit F δ) (z : Solver F δ)

def Node.finish := v.endAt e z (duration u)

theorem Node.completed : (view x (v.finish e z)).live = ∅ := by
  have q : x.1.rows ≤ u^12 := by have := v.scope.space;omega
  have t := duration_enough v.scope.positive q
  obtain ⟨b,w⟩ := v.prefix_record e z (duration u)
  obtain ⟨h,j⟩ := v.origin.bound w.path
  have z₀ := available_le x u v.B
  have l := w.elapsed
  unfold timeRoom at l
  rcases v.stopped e z (duration u) with k|k
  · exact (v.run e z (duration u)).zero k
  omega

theorem Node.end_good : Good x c u N (v.finish e z) :=
  (v.run e z (duration u)).good

end NR53.Branched.Rescan.Outer
