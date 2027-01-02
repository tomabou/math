import NR15.Flag.CrossRun
/-! One debt bound pays for both parts of a numerical pass, in
either direction. The pulse data used in the bound are not input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Crossing
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Dyad
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t : ℕ} {back c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {d : Mem (Event F)} {S U : Set ℕ} {P Q R : Claim F}
    {G H M : Mem F}


open Sluice
variable {x : Packet F} {r a b v u : ℕ} {w : ℝ}

structure Bill (x : Packet F) (d : Mem (Event F)) (o : ℕ) (δ : ℝ)
    (n r u a b v : ℕ) (w : ℝ) : Prop where
  ray : Sluice.Law x.1 n
  sound : Rotor.Sound (tape x) r
  sized : Rotor.Sized (tape x) (config x) n r
  map : ∀ i < depth x.1, (((path x.1).2 i).1) = d (o+i)
  turn : ((rows x.1).1+depth x.1+2)*(cols x.1).1 ≤ u*a
  probe : (cols x.1).1*r ≤ u*a
  heavy : n*cap x.1 ≤ u*b
  owed : Debt.value (rule d) a b o (depth x.1) ≤ v
  sweep : Debt.rayPrice δ (chart x.1) u v ≤ w
  arms : Rotor.charge δ (tape x) (config x) r u v ≤ w

namespace Bill
variable (m₀ : Bill x d o δ n r u a b v w)
include m₀
theorem adequate : 1+(depth x.1:ℝ) ≤ w := Rotor.minimum.trans m₀.arms

theorem grid (z : 0 < δ) :
    (((rows x.1).1+depth x.1+2 : ℕ):ℝ) * ((depth x.1:ℝ)+1+(cols x.1).1) ≤ w := by
  have h : 1 ≤ (((cap x.1*cap x.1:ℕ):ℝ)^δ) := Real.one_le_rpow
    (Nat.one_le_cast.mpr (Nat.mul_pos m₀.ray.positive m₀.ray.positive)) z.le
  let p := Shear.shortBill (rows x.1).1 (cols x.1).1 (depth x.1) (cap x.1) 0 0 0
  have y : ((2*(p+8*u*v):ℕ):ℝ) ≤ w :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) h).trans m₀.sweep
  apply le_trans _ y
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,← Nat.cast_add,← Nat.cast_mul]
  apply Nat.cast_le.mpr
  have e : depth x.1+1+(cols x.1).1 ≤
      depth x.1 + logFactor (rows x.1).1 + 2 + (cols x.1).1*(0+5) := by omega
  have q := Nat.mul_le_mul_left ((rows x.1).1+depth x.1+2) e
  have g : _ ≤ p := q.trans (Nat.le_add_right _ (0 * cap x.1 * 0))
  exact g.trans (by omega)

end Bill
end NR15.Flag.Aux.Crossing

