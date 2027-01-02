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

theorem side_twice {R₀ v w : ℕ} (p : 0 < v) (g : v ≤ w) (q : w ≤ 2*v) :
    side R₀ v ≤ 2*side R₀ w := by
  have y : R₀ < side R₀ w * w := by
    have := Nat.mod_add_div R₀ w
    have := Nat.mod_lt R₀ (lt_of_lt_of_le p g)
    rw [side,mul_comm,Nat.mul_succ]
    omega
  have z := lt_of_lt_of_le y (Nat.mul_le_mul_left _ q)
  rw [← mul_assoc,mul_comm (side R₀ w)] at z
  exact (Nat.div_lt_iff_lt_mul p).mpr z

theorem Period.close (a : Period t n w i V) (p : cutoff R < V.live.card) :
    side R w ≤ side R V.live.card ∧ side R V.live.card ≤ 2*side R w :=
  ⟨a.price (by omega),side_twice (by omega) a.down a.twice⟩

theorem capital_le (t : Stage F) (n f : ℕ) (r : ℕ) : r ≤ capital t n f*r :=
  Nat.le_mul_of_pos_left _ (capital_pos ..)

theorem charge_guard (a : Period t n w i V)
    (g : cutoff R < V.live.card) (u : Advance t n f V X W Y k l q) :
    V.live.card*k + stored t W Y ≤ stored t V X +
      4*C*(R*R*side R w*q + R*l) := by
  have eq : Amount.weighted R V.live.card l q ≤ 2*(R*R*side R w*q+R*l) := by
    have h := Nat.mul_le_mul_right q (Nat.mul_le_mul_left (R*R) (a.close g).2)
    unfold Amount.weighted
    rw [mul_left_comm _ 2, mul_assoc 2] at h
    rw [mul_add]
    omega
  refine u.bill.trans (Nat.add_le_add_left ?_ _)
  calc
    _ ≤ 2*C*(2*(R*R*side R w*q+R*l)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (principal t n f)) eq
    _ = _ := by ring


end NR15.Ages
