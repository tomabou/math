import FastLDMI.Gate.Route.Child
import FastLDMI.Gate.Route.Tape
import FastLDMI.Audit.CallTree.Flatten

/-! # A change to the command relation only -/

namespace FastLDMI.Gate.Route
open CallTree Numeric Numeric.Entry Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3800
set_option maxHeartbeats 270000
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] {n x y : ℕ} {v : Backend n x y K}
    {F : Operation (Fin (Entry.Code.width v.m (labels n x y))) (Fin v.m) v.state}

abbrev replace (v : Backend n x y K)
    (F : Operation (Fin (Entry.Code.width v.m (labels n x y))) (Fin v.m) v.state) :
    Backend n x y K :=
  {v with engine := swap v.engine F}

variable (h : Widen v.engine F)

include h in
theorem lifts : Extends (calls v) (calls (replace v F)) where
  first := fun {x y k} => h.invoke (C:=v.storage) (k:=v.height) (s:=.first x) (y:=y) (t:=k)
  next := fun {x y k} => h.invoke (C:=v.storage) (k:=v.height) (s:=.next x) (y:=y) (t:=k)

theorem reserve :
    (lifts h).Simulates (Whole.reservedScript v) (Whole.reservedScript (replace v F)) :=
  ((lifts h).localOp (Reduction.Physical.reserve v.multiplier v.small)).seq (lifts h).main

variable [DecidableEq K]

theorem through : (lifts h).Same (Whole.pass v) (Whole.pass (replace v F)) :=
  ((reserve h).script.feed.splice _ _).one

theorem execute : (lifts h).Same (Whole.outer v) (Whole.outer (replace v F)) :=
  fun _ _ _ e => (through h).splice _ _ e

end

end FastLDMI.Gate.Route
