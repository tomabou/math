import NR53.TieLabDigitMarked
import NR53.TightRate

/-! Project the terminal supporting data, keeping the actual private prices. -/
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
variable (t : Phase.Trial F) (ed : Edition F δ)

def storeAt := (ed.data t).2.2.1.1
def tips := (ed.data t).2.2.1.2.2

theorem compact_board (b : Board F) (g : Good t.task (weights t) (root t) (span t) b)
    (empty : (view t.task b).live = ∅) :
    ∃ (n : ℕ) (a : Fin t.task.1.pairs × Bool ≃ Fin n),
      Terminal.Compact t.task.1.matrix (markedCost (weights t) (view t.task b).marks)
        (Extra.encode (t.x.decode b.2.1.1) (univ : Selection (extra t.a)))
        b.2.2.1.1 b.2.2.1.2.2 a := by
  have h := g.full
  rw [empty] at h
  obtain ⟨n,a,w⟩ := Terminal.compact h g.labels g.ordered
  have k : Extension t.x.matrix (physical t.x t.a) := Stamp.extension t.valid
  have m := forced (J:=chosen (t.x.pairs+extra t.a) b.2.1.1) k w.basis
  rw [front_chosen] at m
  refine ⟨n,a,?_⟩
  change Terminal.Compact _ _ (Extra.encode (chosen t.x.pairs b.2.1.1) _) _ _ _
  rw [← m]
  exact w

theorem marked_terminal :
    ∃ (n : ℕ) (a : Fin t.task.1.pairs × Bool ≃ Fin n),
      Terminal.Compact t.task.1.matrix (money t ed)
        (Extra.encode (t.x.decode (basis t ed)) (univ : Selection (extra t.a)))
        (storeAt t ed) (tips t ed) a :=
  compact_board t (ed.data t) (ed.good t) (ed.done t)

/-! Encode the printed panel and its remaining marks. -/
def parts : Tight.Format F :=
  Tight.prepare t.x (basis t ed) (tips t ed) (storeAt t ed)

def result := Tight.realize (parts t ed)

def next : Carry F := (basis t ed,markMap t ed,(result t ed).pack)

end NR53.Branched.Rescan.Outer
