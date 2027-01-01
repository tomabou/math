import FastLDMI.Blocking.Pipe.Wide.Active

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800
variable {V W D K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q ℓ C G L M : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels} {z : Slots} {bal : Curve.Balanced d}
open BandInput Mosaic
variable {u : BandInput d V W D K} {live : SetOf d} {ω : BandInput.Swift.Reader}
variable {x : Tools} {out : u.Log live} {m₀ : Archive.State d K} {c₀ : Archive.Context d K}

def tariff (d : Curve.Sizes) (c : ℕ) := searches d.capacity * c

def allowance (d : Curve.Sizes) (c v : ℕ) :=
  10^25*tariff d c*(v+d.trail)

theorem levy (a : Covers x d k c t) : d.capacity*d.bulk ≤ tariff d c :=
  a.column.area.trans (Nat.le_mul_of_pos_left _ (Fuel.search_pos _))

theorem pickup (a : Covers x d k c t) : d.bulk ≤ tariff d c :=
  (Nat.le_mul_of_pos_left _ (positive_capacity a.balance)).trans (levy a)

/-- The buffer width may exceed the inner dimension of one multiplication.
The same chunk count that licenses the columns pays for the initial
scan of the buffer in each call. -/
theorem credit (e : z.Licensed C) (a : Curve.Balanced z.area) (k : ℕ) :
    z.area.capacity * k * z.area.bulk ≤ z.columnFee C k*z.area.trail := by
  have p := Slots.root_pos e.toCapacity (positive_capacity a)
  have q := Slots.speed_pos e.toCapacity a
  have w : z.area.successes ≤ z.root :=
    (Nat.le_mul_of_pos_left _ a.top).trans e.weight
  have r : z.root ≤ z.area.trail := by
    apply (Nat.mul_le_mul_right_iff a.successesPos).mp
    rw [a.lines,←e.depth]
    exact Nat.mul_le_mul_left _ w
  have u := Nat.div_add_mod k z.grain
  have v : k ≤ (k/z.grain+1)*z.grain := by
    have j := Nat.mod_lt k (show 0 < z.grain by rw [e.inner];exact Nat.mul_pos p q)
    rw [add_mul,one_mul,mul_comm (k/z.grain)]
    omega
  have b : k ≤ z.spread C k * (z.area.trail*z.speed) := by
    refine v.trans (Nat.mul_le_mul ?_ ?_)
    · exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) e.fixed)
    rw [e.inner]
    exact Nat.mul_le_mul_right _ r
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b)).trans (le_of_eq (by
    unfold Slots.columnFee
    ring))


end
end FastLDMI.Blocking.Tree.Tier.Wide
