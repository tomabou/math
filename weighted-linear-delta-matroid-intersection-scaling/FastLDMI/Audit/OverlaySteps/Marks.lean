import FastLDMI.Audit.OverlaySteps.Pivot
import FastLDMI.Audit.OverlaySteps.Flags

/-! Compute the affected rows by a scan with scalar tests. -/

namespace FastLDMI.Audit.OverlaySteps
open HI HI.Code LDMI Format
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

local notation "W" => V T I R
local notation "J" => direct W
local notation "E" => border W K
local notation "D" => remove W K

namespace Realize

def insertMark : Realize ((E).pair J) bit (insMarks z K) := by
  let a := left z K E J
  let i := right z K E J
  let M := a.fst
  let H := a.snd.fst
  let b := a.snd.snd.fst
  let r := a.snd.snd.snd.fst
  let c := a.snd.snd.snd.snd.fst
  let nz := (M.entry i i).isZero.bnot
  let inner := (H.hasV i).both (M.entry c i).isZero.bnot
  let cells := (i.eqV b).either ((i.eqV r).either (nz.either inner))
  unfold insMarks
  apply Realize.cast
  apply Realize.cap
  exact cells

def deleteMark : Realize ((D).pair J) bit (delMarks z K) := by
  let a := left z K D J
  let i := right z K D J
  let b := a.snd.fst
  let r := a.snd.snd
  let nz := (a.fst.entry i r).isZero.bnot
  let cells := (i.eqV b).either ((i.eqV r).either nz)
  unfold delMarks
  apply Realize.cast
  apply Realize.cap
  exact cells

end Realize
end
end FastLDMI.Audit.OverlaySteps
