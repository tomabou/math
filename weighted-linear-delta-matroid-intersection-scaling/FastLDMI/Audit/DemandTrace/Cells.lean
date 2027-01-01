import FastLDMI.Audit.DemandTrace.Number
import FastLDMI.Global.Slate.Pointer

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Arbor HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {V W A K : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Field K] [DecidableEq K]

def mkCell (q : V → ℤ) (r : V → ℕ) (f : Spoke.Engine V K) (w : Spoke.Writer V) :
    Replay (Spoke.mkCell q r f w) :=
  link (reference q) fun a =>
  link (reference r) fun b =>
  link (reference f) fun c =>
  link (reference w) fun d =>
  reference (Spoke.Cell.mk a b c d)

def newborn (K : Type) (v : Axis V) (q : V → ℤ) (h : V) :
    Replay (Spoke.newborn K v q h) := by
  refine link (tab v ?_) ?_
  · intro i
    exact link (eqIndex v i h) fun b =>
      test b (fun _ => literal 0) (fun _ => literal 1)
  intro r
  exact mkCell q r (Spoke.instant V K) (Spoke.writeLeaf h)

def find (x : Slate.Index V A) (i : V) (m : ℕ) : Replay (Slate.find x i m) :=
  link (read x i) fun r => read r m

def atHead (R : Slate.Register V W K) (f : Spoke.Cell V K) (z : V → ℕ) (i : V) :
    Replay (Slate.atHead R f z i) :=
  link (read z i) fun m =>
  link (find R i m) fun b =>
  option b (fun _ => reference f) fun e => reference e.cell

def load (v : Axis V) (q : V → ℤ) (h : V) (z : V → ℕ) (R : Slate.Register V W K) :
    Replay (Slate.load v q h z R) :=
  link (newborn K v q h) fun f =>
  tab v (atHead R f z)

/-- The two references saved by the constant-size constructor point
to these charged operations when the cell is subsequently used. -/
def instant (x : V → K) : Replay (Spoke.instant V K x) :=
  reference x

def writeLeaf (h i : V) (x : V → Bool) : Replay (Spoke.writeLeaf h i x) :=
  link (put x h true) fun y => put y i true

end
end FastLDMI.Audit.DemandTrace
