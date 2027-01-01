import FastLDMI.Blocking.Pipe.Scalar.Refresh

/-! The rounded grid translates all full-screen checks and all credits issued to one full set of fresh columns into the same global account. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

variable {l : Layout n ℓ N} {D : Finset (Fin ℓ)}

open Screen

def meterScale (d : Curve.Sizes) := d.group*d.side
def every (d : Curve.Sizes) (t : ℕ) :=
  Screen.fee t d.successes d.levels d.side + 100*(d.capacity+1)
def marking (d : Curve.Sizes) (t : ℕ) := Screen.allowance t d.successes d.side

theorem meter_pos (h : Curve.Balanced d) : 0 < meterScale d :=
  Nat.mul_pos (group_pos h) (side_pos h)

theorem fresh_all (h : Rates x C d) :
    marking d (checkCost x C) * d.capacity =
    50000000 * account x C * meterScale d := by
  unfold marking Screen.allowance meterScale
  rw [←h.checkPay,checkCalls,←h.shape.lines,←h.shape.grouped]
  ring

theorem capacity_pay (h : Rates x C d) :
    (d.capacity+1)*d.successes ≤ 2*account x C := by
  have l := h.shape
  have v := h.pointers
  have y := (Nat.le_mul_of_pos_right d.trail (group_pos l)).trans v.area
  have a : d.capacity ≤ checkCost x C*d.successes :=
    l.lines.ge.trans (Nat.mul_le_mul_right _ y)
  have b := Nat.mul_pos v.work l.successesPos
  have q := Nat.mul_le_mul_right d.successes
    (show d.capacity+1 ≤ 2*(checkCost x C*d.successes) by omega)
  have z := Nat.le_mul_of_pos_right (d.successes*d.successes) l.top
  have r := Nat.mul_le_mul_right (checkCost x C) z
  rw [←h.checkPay,checkCalls]
  ring_nf at r q ⊢
  omega

theorem every_pay (h : Rates x C d) :
    every d (checkCost x C)*d.successes ≤
      9200000*account x C*(Nat.log 2 (d.side+1)+1) := by
  have r := capacity_pay h
  rw [←h.checkPay,checkCalls] at r ⊢
  unfold every Screen.fee
  ring_nf at r ⊢
  omega

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
