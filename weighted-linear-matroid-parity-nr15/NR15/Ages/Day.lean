import NR15.Ages.Wallet
import NR15.Ages.Balances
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
local notation "L" => bond t n f p D
local notation "B" => denom t n f p d D
local notation "s" => side (radius t) w

private theorem join {h e u x y v z a b j k l : ℕ}
    (q : e+y ≤ x+4*a*h) (p : 0 < a) (r : 8*a ≤ l)
    (m : h+v ≤ u+(b+1)*k) (t : z ≤ j + 8*a*k) :
    h+e+(y+z+l*v) ≤ x+j+l*u + l*(b+2)*k := by
  have n := Nat.mul_le_mul_right h (show 4*a+1 ≤ l by omega)
  rw [add_mul,one_mul] at n
  have e₁ := Nat.mul_le_mul_left l m
  rw [mul_add,mul_add,← mul_assoc l (b+1)] at e₁
  have e₂ := Nat.mul_le_mul_right k r
  rw [show l*(b+2)*k = l*(b+1)*k+l*k by ring]
  omega

theorem fund (a : Period t n w i V)
    (g : cutoff R < V.live.card) (u : Advance t n f V X W Y k l q)
    (h : Spent R s p d D q l c c') :
    daily t w k l q V + worth t n f p d D w (i+1) c' W Y ≤
    worth t n f p d D w i c V X + B * debit R V.live.card l := by
  have le := Nat.mul_le_mul_left (R*R) (a.close g).1
  have b₀ : R*R*s + R*l ≤ debit R V.live.card l :=
    Nat.add_le_add_right le _
  have hs : Amount.weighted R w l q + saved R s p d c' ≤
      saved R s p d c + (allowance p d D+1)*debit R V.live.card l := by
    have y := Nat.mul_le_mul_left (allowance p d D) b₀
    unfold Spent at h
    unfold Amount.weighted
    rw [Nat.succ_mul]
    have x : R*l ≤ debit R V.live.card l := (Nat.le_add_left ..).trans b₀
    omega
  have o : reserve t n f w (i+1) ≤ reserve t n f w i + 8*C*debit R V.live.card l := by
    have x := Nat.mul_le_mul_left (8*C) le
    unfold reserve debit
    rw [Nat.mul_succ,mul_add,mul_add (8*C) (R*R*side R V.live.card)]
    omega
  exact join (charge_guard a g u) (capital_pos ..) (bond_ge ..) hs o


end NR15.Ages
