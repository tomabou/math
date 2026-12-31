import NR53.TieLabDigitRunner
import NR53.TieLabFrontOptimal
import NR53.TieLabDigitRun

/-! The final feasible dictionary carries the exact effective costs. -/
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

structure Edition (F : Type) [Field F] [DecidableEq F] (δ : ℝ) where
  e : Guard.Kit F δ
  z : Solver F δ
  data : Phase.Trial F → Board F
  good : ∀ i : Phase.Trial F, Good i.task (weights i) (root i) (span i) (data i)
  done : ∀ i : Phase.Trial F, (view i.task (data i)).live = ∅
  cost : Paced F Phase.Trial.input (fun i => display (data i))
      (fun i => runPrice i e z) (fun i => pause i z)

def edition (e : Guard.Kit F δ) (z : Solver F δ) : Edition F δ :=
  ⟨e,z,fun i => last i e z,fun i => good_last i e z,fun i => done_last i e z,pay_run e z⟩

variable (t : Phase.Trial F) (ed : Edition F δ)

def basis := (ed.data t).2.1.1
def markMap := (ed.data t).1.1
def money := markedCost (weights t) (chosen t.task.1.pairs (markMap t ed))
def realMoney := markedCost t.x.weight (t.x.decode (markMap t ed))

theorem at_empty_board (b : Board F) (g : Good t.task (weights t) (root t) (span t) b)
    (empty : (view t.task b).live = ∅) :
    Feasible t.task.1.matrix
      (markedCost (weights t) (chosen t.task.1.pairs b.1.1))
      (view t.task b).dual (chosen t.task.1.pairs b.2.1.1) ∅ := by
  have h := g.ready.valid
  unfold Snapshot.valid at h
  rw [empty] at h
  exact h

theorem at_finish :
    Feasible t.task.1.matrix (money t ed) (view t.task (ed.data t)).dual
      (chosen t.task.1.pairs (basis t ed)) ∅ :=
  at_empty_board t (ed.data t) (ed.good t) (ed.done t)

theorem front_agree (i : Fin t.x.pairs) :
    money t ed (i.castAdd (extra t.a)) = realMoney t ed i :=
  front_marked (h:=extra t.a) t.x.weight (markMap t ed) i

end NR53.Branched.Rescan.Outer
