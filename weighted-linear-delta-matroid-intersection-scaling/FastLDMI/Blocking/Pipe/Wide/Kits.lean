import FastLDMI.Blocking.Pipe.Tier.WideBills
import FastLDMI.Blocking.Pipe.Tier.LiteService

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
  {N m n k b c t h j i r q ℓ C G L M a p f : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels} {z : Slots} {bal : Curve.Balanced d}
open BandInput Mosaic
variable {u : BandInput d V W D K} {live : SetOf d} {ω : BandInput.Swift.Reader}

/-- A single pair of rectangular routines throughout a wide run. The bound
on their inner dimensions is a proof parameter. It is never read by the
program. -/
structure Tools where
  columns : Processor
  pointers : Processor
  base : ℕ

def Slots.tools (z : Slots) : Tools := ⟨z.columns,z.pointers,z.base⟩

structure Covers (x : Tools) (d : Curve.Sizes) (k c t : ℕ) : Prop where
  balance : Curve.Balanced d
  column : Coupon x.columns x.base d.capacity d.bulk k c
  pointer : Coupon x.pointers x.base d.trail d.group k t
  sparse : d.levels*d.levels ≤ d.side

theorem covers (e : z.Licensed C) (a : Curve.Balanced z.area) (k : ℕ) :
    Covers z.tools z.area k (z.columnFee C k) (z.pointerFee C k) := by
  refine ⟨a,e.large k,e.smallJobs k,?_⟩
  rw [side_eq _ a,← a.batch]
  have h : z.area.levels ≤ z.area.successes := by
    by_contra! j
    have m := Nat.mul_self_lt_mul_self j
    have u := Nat.le_mul_of_pos_right (z.area.levels*z.area.levels) a.top
    rw [e.scale] at u
    omega
  exact Nat.mul_le_mul h (Nat.le_mul_of_pos_left _ a.positive)

variable {x : Tools}

theorem scale_ok (a : Covers x d k c t) :
    Activation.Inquiry.scale d.group d.side 0 ≤ 8*(t*d.successes) := by
  have y := a.balance
  have g := group_pos y
  have s := side_pos y
  have u : d.group ≤ d.trail := (Nat.le_mul_of_pos_right _ y.top).trans y.grouped.le
  have r : d.group*d.side ≤ t*d.successes := by
    rw [side_eq d y,show d.group*(d.successes*d.group) = d.group*d.group*d.successes by ring]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ u).trans a.pointer.area)
  have v := Nat.mul_le_mul (show d.group+1 ≤ 2*d.group by omega)
    (show d.side+1 ≤ 2*d.side by omega)
  unfold Activation.Inquiry.scale
  ring_nf at v ⊢
  omega


end
end FastLDMI.Blocking.Tree.Tier.Wide
