import NR15.Root.Port
import NR15.DP.Class

/-! Wire format for the part of a WP epoch between two successful
pivots. All arrays use zero-based names. A normal packet continues
under the hypothesis that every earlier test has failed. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Root.Port
open NR53 NR15.DP
variable {F : Type} [Field F]

/-- A numerical name and its black bit. -/
abbrev Name := ℕ × Bool
/-- (opcode,serial), first name, second name, optional common leader+1. -/
abbrev Event := (ℕ × ℕ) × Name × Name × ℕ
abbrev Events := ℕ × Mem Event
/-- source row id, name of its output axis. -/
def source (i : ℕ) (o : Name) : Event := ((0,i),o,(0,false),0)
/-- consecutive transit row id, output row, input column and optional
common leader. A nonzero leader marks a second-kind group. -/
def append (i : ℕ) (o u : Name) (leader : ℕ) : Event := ((1,i),o,u,leader)
/-- terminal serial number, hub and arm column names. -/
def compare (serial : ℕ) (h y : Name) : Event := ((2,serial),h,y,0)

/-- Count of consumed events, success serial+1 (or 0), selected
position count and ids (including the two source positions), and
the live-position mask. -/
abbrev Result := (ℕ × ℕ) × (ℕ × Mem ℕ) × Mem Bool

/-- A[output,input] - L[output,0..q) R[0..q,input].
All scalar accesses below are output-row first. -/
abbrev Factors (F : Type) := (ℕ × Grid F) × Grid F × Grid F
def width (z : Factors F) := z.1.1
def base (z : Factors F) := z.1.2
def left (z : Factors F) := z.2.1
def right (z : Factors F) := z.2.2
def access (z : Factors F) (i j : ℕ) := base z i j - dot (left z) (right z) (width z) i j
def values (z : Factors F) (input output : Mem ℕ) : Columns F :=
  fun j i => access z (output i) (input j)
def terminal (z : Factors F) (output : Mem ℕ) (a : ℕ) : Col F :=
  fun i => access z (output i) a

end NR15.Root.Port
