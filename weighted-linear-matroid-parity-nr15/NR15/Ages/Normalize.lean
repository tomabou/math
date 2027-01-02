import NR15.Ages.Period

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

/-- Integer rounding in the analysis only. -/
theorem normalize {B h e x y : ℕ} (p : 0 < B) (z : e+y ≤ x + B*h) :
    e/B + y/B ≤ x/B + h := by
  have a : e/B+y/B ≤ (x+B*h)/B := by
    apply (Nat.le_div_iff_mul_le p).mpr
    rw [mul_comm,mul_add]
    exact (Nat.add_le_add (Nat.mul_div_le ..) (Nat.mul_div_le ..)).trans z
  rwa [Nat.add_mul_div_left _ _ p] at a

theorem receipt {B e x : ℕ} (p : 0 < B) (u : 1 ≤ x) : e ≤ B*(x+e/B) := by
  have a := Nat.mod_lt e p
  have b := Nat.mod_add_div e B
  have k := Nat.le_mul_of_pos_right B u
  rw [mul_add]
  omega


end NR15.Ages
