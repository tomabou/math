import NR53.TieLabLaneJoint
import NR53.CeilingCost

/-! Classify the movement using the actual forest and the current survivor count. -/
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

variable (y : Trip F) (v : I → Trip F) (e : Guard.Kit F δ) (z : Solver F δ)

instance Trip.sideDec : Decidable y.side :=
  inferInstanceAs (Decidable (y.t < y.u^5 ∨ y.u^8 < y.t))

def Trip.call (r : y.branch ≠ true) (a : ¬ y.side) : Call F :=
  ⟨y.x,y.c,y.u,y.N,y.b,⟨y.good,y.scope,
    le_of_not_gt (fun h => a (Or.inl h)),le_of_not_gt (fun h => a (Or.inr h)),
    Bool.eq_false_iff.mpr r⟩,y.boundedArea⟩

include e
theorem pay_branch :
    Paid F (fun i => (v i).incoming) (fun i => (v i).branch) (fun i => (v i).cap δ) := by
  have q := trip_square v e.pos
  have h := Forest.paid_plan (F:=F) (m:=fun i => (v i).x.1.rows)
    (p:=fun i => (v i).x.1.pairs)
    (w:=fun i => (v i).b.2.1.2) (a:=fun i => (v i).charged)
    (t:=fun i => tree (v i).x (v i).b) q (fun i => by have := (v i).scope.space;omega)
    (fun i => (v i).cap_p e.pos) (fun i => by
      change (v i).x.2.1+1 < (v i).u^12
      have := (v i).scope.space
      have := (v i).scope.size
      omega)
  exact (pay_ask v e.pos).seq h.fst.snd

theorem pay_side :
    Paid F (fun i => (v i).incoming) (fun i => decide (v i).side)
      (fun i => (v i).cap δ) := by
  have b := Fixed.var (F:=F) (X:=ℕ × ℕ)
  have t := (b.snd.lt (b.fst.seq (fixed_power 5))).either
    ((b.fst.seq (fixed_power 8)).lt b.snd)
  refine ((pay_statement v e.pos).fst.snd.fst.thenFixed t (trip_budget v)).congr ?_
  intro i
  by_cases h : (v i).t < (v i).u^5 <;>
    simp [Trip.statement,Trip.setting,Trip.side,h]
  rfl

end NR53.Branched.Rescan.Outer
