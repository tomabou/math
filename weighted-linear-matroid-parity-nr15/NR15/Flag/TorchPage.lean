import NR15.Flag.TorchEmit
import NR15.Flag.BrineKnown
/-! A dual row travels in reverse chronological order on the actual
local coordinate lists. At each step every physical entry is touched
a constant number of times. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave

abbrev Page (F : Type) := (Slip.Ticket F × Bool) × Mem Bool
abbrev InRow (F : Type) := Page F × Mem F
abbrev Input (F : Type) := (Page F × Mem ℕ) × Mem F

def page (x : Slip.Ticket F × Bool) : Page F :=
  (x,bit (Fold.fringe (Slip.shelf x.1)))

def seats (x : Page F) :=
  if x.1.2 then Fold.body (Slip.shelf x.1.1) else Fold.core (Slip.shelf x.1.1)
def pivot (x : Page F) := Slip.head x.1.1
def dst (x : Page F) :=
  if x.1.2 then Slip.firstDepth x.1.1 else Slip.lastDepth x.1.1
def src (x : Page F) :=
  if x.1.2 then Slip.lastDepth x.1.1 else Slip.lastDepth x.1.1+1
def fresh (x : Page F) (i : ℕ) := x.1.2 && x.2 i
def gate (x : Page F) (i : ℕ) :=
  if fresh x i then Fold.exitAt (Slip.shelf x.1.1) i else src x

def charge (x : Page F) (i : ℕ) :=
  flow x.1.1.1.1.1 i (dst x) (gate x i)
def base (x : Page F) := Slip.wage x.1.1 (src x) (pivot x)
def rise (x : Page F) := Slip.wage x.1.1 (dst x) (pivot x)
def each (x : Page F) (i : ℕ) := Slip.wage x.1.1 (gate x i) i
def low (x : Page F) (i : ℕ) := Slip.wage x.1.1 (gate x i) (pivot x)
def swing (x : Page F) := rise x - base x
def band (x : Page F) (t : ℤ) := (base x+t,2*rise x-base x+t)

def start (x : Page F) : Mem F := store (fun _ => 0) (pivot x) 1
def downAt (x : InRow F) (i : ℕ) := x.2 i + charge x.1 i * x.2 (pivot x.1)
def down (x : InRow F) := emit (seats x.1) id (downAt x) (fun _ => 0)

def billAt (x : Input F) (i : ℕ) :=
  let v := x.1.1
  if i = pivot v then (0:F) else if each v i ≤ 2*rise v - low v i then
    if fresh v i then charge v i else x.2 (x.1.2 i)
  else 0
def bill (x : Input F) := emit (seats x.1.1) x.1.2 (billAt x) (fun _ => 0)

variable {X : Type} {P : X → Page F} {b : X → ℕ}
theorem fixed_charge (u : Fixed F P) (k : Fixed F b) :
    Fixed F (fun i => charge (P i) (b i)) := by
  have t := u.fst.fst.fst.fst.fst
  exact fixed_flow t k (show Fixed F (fun i => dst (P i)) by circuit)
    (show Fixed F (fun i => gate (P i) (b i)) by circuit)

theorem fixed_rise (u : Fixed F P) : Fixed F (rise ∘ P) :=
  Slip.fixed_wage u.fst.fst (show Fixed F (fun i => dst (P i)) by circuit)
    (show Fixed F (fun i => pivot (P i)) by circuit)

theorem fixed_base (u : Fixed F P) : Fixed F (base ∘ P) :=
  Slip.fixed_wage u.fst.fst (show Fixed F (fun i => src (P i)) by circuit)
    (show Fixed F (fun i => pivot (P i)) by circuit)

end NR15.Flag.Aux.Torch
