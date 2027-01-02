import NR53.BundleLapName
import NR53.BundleIntakeProgramme
import NR53.TraceGridCandidate

/-! Deleting the old numerical grid and old normalization factors preserves each transition of the physical run, including both charged passes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open Front Panel Scope OrderTree Front.Look Splice Recall
variable {F X : Type} [Field F] [DecidableEq F]
  {a : Data F} {p : Tablet F} {b : Directory} {m : Manual F} {h : Splice.Settings F}
  {f f' : LineUp F} {s : ShiftSource F} {z : Pause F} {d : Ids}
  {i j k l t : ℕ}

def bareConfig (u : Reserve.Config F) : Reserve.Config F :=
  let d := u.1.1
  (((d.1,d.2.1,fun _ _ => 0,fun _ => 0),u.1.2),u.2)

def bareShift (s : ShiftSource F) : ShiftSource F := (bareConfig s.1,s.2)

def bareManual (m : Manual F) : Manual F := ((m.1.1,bareShift m.1.2),m.2)

end NR53.Reserve.Bundle
