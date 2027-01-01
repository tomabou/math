import FastLDMI.Audit.Harvest.Core
import FastLDMI.Global.Marked.Attempt

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

def openBand (x : Packet T I K) : Replay (Marked.openBand x) :=
  link (first x) fun y =>
  link (second x) fun z =>
  link (first z) fun o =>
  pair y o

def readTree (x : Band T I K) : Replay (Marked.readTree x) :=
  link (first x) fun y =>
  link (reference y.snap) fun z =>
  reference z.tree

def attach (x : Band T I K) (C : Cargo T I K) : Replay (Marked.attach x C) :=
  link (first x) fun y =>
  link (second x) fun z =>
  link (pair z C) fun a =>
  pair y a

def request (x : Packet T I K) (b : ℕ × ℕ) : Replay (Marked.ask x b) := by
  refine link (first x) ?_
  intro u
  refine link (second x) ?_
  intro p
  refine link (second p) ?_
  intro C
  refine link (reference u.snap) ?_
  intro f
  refine link (reference f.tree) ?_
  intro X
  refine link (reference u.active) ?_
  intro l
  refine link (pair l b) ?_
  intro r
  refine link (pair C r) ?_
  intro s
  exact pair X s

def ask (x : Packet T I K) (b : ℕ × ℕ) :
    Steps.Evaluation (Store (Axes T I) K × Cargo T I K × Finset T × ℕ × ℕ) :=
  (request x b).act

theorem ask_exact (x : Packet T I K) (b : ℕ × ℕ) :
    (ask x b).Emits (Marked.ask x b).val (Marked.ask x b).time := (request x b).ok

theorem ask_length (x : Packet T I K) (b : ℕ × ℕ) :
    (ask x b).events.length = 29 := by
  rw [(ask_exact x b).2]
  rfl

end
end FastLDMI.Audit.MarkedTrace
