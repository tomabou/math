import NR15.Blank.Entry
import NR15.Split.Tag
import NR15.Stairs.Guided
import NR15.Tier.FiStorm
import NR15.Tier.GeStorm
import NR15.Capture.Bridge
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Gangway

open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
open NR15.Root.Solo NR15.Root.Solo.Relaunch NR53.Branched.Rescan.Period
open NR15.Flag NR15.Flag.Macro NR15.Flag.Macro.Migrate NR15.Digit
open NR15.Tenure NR15.Payments NR15.Flag.Lobby
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ}
  {h : Pitch} {N H a b M : ℕ} {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {L : Port.Book F} {u : Port.Data F} {E clocks : Mem ℕ} {deck : Deck F}
  {ι : Type*} {δ : ℝ} {T : ι → ℝ} {y : Bunch F}


open NR15.Flag.Aux.Cassette
open scoped RoomZero

set_option synthInstance.maxSize 50000 in
def vacant (F : Type) [Field F] [DecidableEq F] : Deck F := blank F (Deck F)

def beginAt (n m N H a : ℕ) (u : Port.Data F) : ℕ × Bunch F :=
  let y := enroll n m N H a u
  (y.1,(y.2.1,NR15.Blank.log F n,y.2.2),vacant F,Stack.empty)

def endAt (n p N H a : ℕ) (y : Bunch F) (L : Port.Book F) : Port.Data F :=
  disembark n p N H a y.1.1 y.1.2.2 L

@[simp] theorem empty : (beginAt n m N H a u).2.2.2 = Stack.empty := rfl

@[simp] theorem top_width (h : Pitch) : h.width (h.d+1) = h.H := by
  simp [Pitch.width]

set_option synthInstance.maxSize 50000 in
theorem fixed_vacant {A : Type} : Fixed F (fun _ : A => vacant F) := zero

end NR15.Stairs.Gangway

