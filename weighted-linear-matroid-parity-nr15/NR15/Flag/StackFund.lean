import NR15.Flag.StackSound
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Payments


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR15.Spine
variable {i : ℕ} {Z S : Type}
open NR15.Ages NR15.Tenure NR15.Boundary
variable {l a w p D : ℕ} {c c' : Mem ℕ} {U : t.Snapshot}
local notation "R" => radius t
local notation "cube" => radius t * radius t * radius t


namespace Plan
variable {r : Plan F Z} {base : Stage F → ℝ}



variable {E : Z → Mem ℕ} (e : r.Admits base δ k h)
include e

theorem stack_scale (t : Stage F) :
    base t * (2*r.unitSize t:ℕ) ≤ ((r.d+5)*k:ℕ) * (Mid.unit δ h t : ℝ) := by
  have w := mul_le_mul_of_nonneg_left (e.scale t) (Nat.cast_nonneg (α:=ℝ) (r.d+5))
  unfold unitSize
  rw [show 2*((r.d+5)*r.B t)=(r.d+5)*(2*r.B t) by ring,
    Nat.cast_mul, Nat.cast_mul (r.d+5) k]
  rw [mul_left_comm, mul_assoc]
  exact w

theorem stack_part (t : Stage F) (m : ℕ) :
    rate base t m ≤ ((r.d+5)*k:ℕ) * fee δ h t (m/r.unitSize t) := by
  have a := receipt (r.unit_pos t)
    (Nat.mul_pos (radius_pos t) (radius_pos t)) (e:=m)
  have u := Nat.le_mul_of_pos_left (radius t*radius t+m/r.unitSize t) (r.unit_pos t)
  have y : radius t*radius t+m ≤ 2*r.unitSize t*(radius t*radius t+m/r.unitSize t) := by
    rw [mul_assoc,two_mul]; exact Nat.add_le_add ((Nat.le_add_right ..).trans u) a
  calc
    _ ≤ base t * (↑(2*r.unitSize t*(radius t*radius t+m/r.unitSize t):ℕ):ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr y) (e.nn _)
    _ ≤ _ := by
      rw [Nat.cast_mul,← mul_assoc,fee,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (stack_scale e t) (Nat.cast_nonneg _)

theorem Accounted.funded (a : r.Accounted E base q) : (r.stack E).Funded δ h r.n q :=
  { a.toChecked.works with
    kickoff := a.first.grow k (fun _ => whole e _)
    advance := a.each.grow ((r.d+5)*k) (fun _ => stack_part e _ _)
    landing := a.last.grow k (fun _ => whole e _) }

end Plan
end NR15.Payments

