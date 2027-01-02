import NR15.Ages.Period
import NR15.Tenure.Pulse
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ages


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR15.Spine
variable {i : ℕ} {Z S : Type}

open NR15.Boundary NR15.Ride
local notation "R" => radius t
local notation "A" => t.array.matrix
variable {U : t.Snapshot} {H K : Selection t.pairs} {b : Port.Book F}

variable {a l w p : ℕ}
local notation "C" => capital t n f
local notation "cube" => radius t * radius t * radius t

open NR15.Tenure
variable {D : ℕ} {c c' : Mem ℕ}

def bond (t : Stage F) (n f p D : ℕ) := 8*capital t n f*(p^D + 1)

def denom (t : Stage F) (n f p d D : ℕ) := bond t n f p D * (allowance p d D + 2)

def worth (t : Stage F) (n f p d D w i : ℕ) (c : Mem ℕ) (V : t.Snapshot)
    (X : Selection t.pairs) :=
  credit t n f w i V X + bond t n f p D * saved (radius t) (side (radius t) w) p d c

def daily (t : Stage F) (w k l q : ℕ) (V : t.Snapshot) :=
  Amount.weighted (radius t) w l q + V.live.card*k

def fresh : Mem ℕ := fun _ => 0

theorem zero (t : Stage F) (n f p d D w : ℕ) (V : t.Snapshot) (X : Selection t.pairs) :
    worth t n f p d D w 0 fresh V X = stored t V X := by
  simp [worth,credit,reserve,saved,pool,fresh]

theorem bond_ge (t : Stage F) (n f p D : ℕ) :
    8*capital t n f ≤ bond t n f p D :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem bond_pos (t : Stage F) (n f p D : ℕ) : 0 < bond t n f p D :=
  lt_of_lt_of_le (Nat.mul_pos (by decide) (capital_pos ..)) (bond_ge ..)

theorem denom_ge (t : Stage F) (n f p d D : ℕ) :
    bond t n f p D ≤ denom t n f p d D :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem denom_pos (t : Stage F) (n f p d D : ℕ) : 0 < denom t n f p d D :=
  lt_of_lt_of_le (bond_pos ..) (denom_ge ..)


end NR15.Ages
