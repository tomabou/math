import NR15.Root.LedgerChosen

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Turn
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Ledger Port
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ} {n m k l : ℕ}

abbrev House (F : Type) := Mem (Ink F) × Mem Bool × Faces
abbrev Ticket (F : Type) := (House F × Stack) × ℕ × ℕ × ℕ
abbrev Work (F : Type) := (ℕ × ℕ) × View F × Phase.Pair F
abbrev Request (F : Type) := Work F × Ticket F
abbrev Cut (F : Type) := Request F × Stack
abbrev Draft (F : Type) := Cut F × Sheet F × Mem Bool
abbrev Asked (F : Type) := Draft F × Phase.Input F
abbrev Formed (F : Type) := Asked F × Phase.Result F
abbrev Receipt (F : Type) := Phase.Result F × Stack × Grid F × Grid F

def picked (x : Request F) := chosenRows x.2.1.2 x.2.1.1.2.1

def pen (x : Cut F) : Hand F :=
  ((2*total x.1.1.2.1,x.2,x.1.2.1.1.1),x.1.2.2.2)

def make (x : Draft F) : Phase.Input F :=
  let y := x.1.1.1
  Phase.plea y.1.1 y.1.2 y.2.1 y.2.2 (settle y.2.1 y.2.2.1.1 x.2.2)

def solved (x : Formed F) : Ledger.Round F :=
  ((x.2.1.1,x.1.1.2.1,x.2.1.2),x.1.1.1.2)

def probe (x : Formed F) := (solved x,2*total x.1.2.2.1.1)
def site (x : Formed F) : Ledger.Link F × ℕ :=
  let t := x.1.1.1.1.2
  ((t.1.1.2.2,solved x),t.2.1)

def cut (x : Request F) := (x,picked x)
def draft (x : Request F) := (cut x,sign (pen (cut x)))
def asked (x : Request F) := (draft x,make (draft x))
def formed (x : Request F) := (asked x,Phase.outcome (asked x).2)
def receipt (x : Request F) : Receipt F :=
  let f := formed x
  (f.2,(solved f).2,send (site f),answerAt (probe f))

theorem quick_picked : Quick F (fun x : Request F => x.2.1.2.1) picked :=
  quick_chosen.compose (show Fixed F (fun x : Request F => (x.2.1.2,x.2.1.1.2.1)) by circuit)

theorem quick_make : Quick F (fun x : Draft F => total x.1.1.1.2.1) make := by
  have b := quick_settle.compose (show Fixed F (fun x : Draft F =>
    (x.1.1.1.2.1,x.1.1.1.2.2.1.1,x.2.2)) by circuit)
  exact Quick.pair (Quick.fixed _ (by circuit))
    (Quick.pair ((Quick.fixed _ (by circuit)).pair b) (Quick.fixed _ (by circuit)))

end NR15.Root.Board.Turn
