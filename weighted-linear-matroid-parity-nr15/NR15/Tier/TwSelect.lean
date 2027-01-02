import NR15.Tier.ToLaunch
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius.March
open NR53 Finset Front Classical NR15.Chamber
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ}
set_option maxHeartbeats 700000


abbrev Hint := ℕ × ℤ × Mem ℤ
abbrev Seat (F : Type) := Vault.Box F × Hint
abbrev Call (F : Type) := (Vault.Box F × ℕ) × ℕ

def width (x : Seat F) := x.1.1.1.1.1.1.1.1
def rows (x : Seat F) := x.1.1.1.1.1.1.1.2
def rem (x : Seat F) := x.1.1.1.1.2.2.1
def time (x : Seat F) := x.2.2.1-(rem x:ℤ)
def arrival (x : Seat F) (i : ℕ) := x.2.2.2 i
def pivots (x : Seat F) := x.1.1.1.1.1.1.2.1
def node (x : Seat F) := x.2.1
def leader (x : Seat F) := pivots x (node x)

def inside (x : Seat F) (i : ℕ) :=
  if pivots x i = leader x then 1 else 0

def off (x : Seat F) (i : ℕ) :=
  if i < rows x ∧ arrival x i ≤ time x ∧ pivots x i ≠ leader x then 1 else 0

def waitAt (x : Seat F) (i : ℕ) :=
  if i < rows x ∧ ¬arrival x i ≤ time x then (arrival x i - time x).toNat else rem x

def prompt (x : Seat F) := leastTime (rem x) (width x) (waitAt x)
def volume (x : Seat F) := totalN (width x) (inside x)
def stray (x : Seat F) := totalN (width x) (off x)
def cue (x : Seat F) := Small.Screen.read (Vault.expand x.1).1
def warm (x : Seat F) := wideAt (cue x).1 (node x)
def static (x : Seat F) :=
  decide (pinAt x.1.1.1.1.1.1 (cue x).1 (node x) = leader x)
def run (x : Seat F) :=
  warm x && decide (2 < volume x) && decide (stray x = 0) && static x

def call (x : Seat F) : Call F := ((x.1,leader x),prompt x)
def pre (x : Seat F) : Vault.Box F := if run x then Desk.launch (call x) else x.1
def hop (x : Seat F) := Vault.step (pre x)
def transit (x : Seat F) := (hop x,x.2)

theorem fixed_in : Fixed F (fun x : Seat F × ℕ => inside x.1 x.2) := by wireStep
theorem fixed_off : Fixed F (fun x : Seat F × ℕ => off x.1 x.2) := by wireStep
theorem fixed_wait : Fixed F (fun x : Seat F × ℕ => waitAt x.1 x.2) := by wireStep

end NR15.Radius.March
