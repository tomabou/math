import FastLDMI.Blocking.Pipe.Wide.Induction

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Tools} {ω : BandInput.Swift.Reader} {τ w : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels}
open Group Archive
variable {p quota : ℕ} {g : Index d → Index d} {A B : Sq K d.capacity}
    {S T P H R U : SetOf d} {s : Sheet d.capacity} {f : Forecast d.capacity K}
    {bal : Curve.Balanced d} {c₀ : Archive.Context d K} {m₀ : Archive.State d K}
    {axis : Axis (Index d)} {z₀ z₁ : Physical d.capacity K} {ll rr : List (Group d.capacity K)}
    {r₁ : Authority d.capacity K} {u v i j : Index d}

variable {y y₁ : Chest d K} {z : PacketInput d K} {D₀ : Table d.capacity K}
    {F₀ : SetOf d} {X : Group d.capacity K} {items : List (Record d.capacity K)}

variable {ans : Answer d K} {report : Result (Answer d K)} {move move₁ : Movement d K}
    {parcel : Extract d.capacity K} {m₁ : Archive.State d K} {pkt : Physical.Packet K d.capacity}
    {pay₀ : (packet y s f).Log (Archive.current (packet y s f))}

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}
variable {α : Epoch.Source d K} {Q Q₁ Q₂ : SetOf d} {r : ℕ} {z₂ : Physical d.capacity K}
  {B₁ B₂ : Sq K d.capacity} {edge : Slots} {D₁ D₂ : Movement d K}
variable {gain fee count calls time check work vol : ℕ}
theorem fresh_all (h : Covers x d w c t) :
    marking d t * d.capacity =
    50000000 * (checkCalls d*t) * meterScale d := by
  unfold marking Screen.allowance meterScale
  rw [checkCalls,←h.balance.lines,←h.balance.grouped]
  ring

theorem capacity_pay (h : Covers x d w c t) :
    (d.capacity+1)*d.successes ≤ 2*(checkCalls d*t) := by
  have l := h.balance
  have v := h.pointer
  have y := (Nat.le_mul_of_pos_right d.trail (group_pos l)).trans v.area
  have a : d.capacity ≤ t*d.successes :=
    l.lines.ge.trans (Nat.mul_le_mul_right _ y)
  have b := Nat.mul_pos v.work l.successesPos
  have q := Nat.mul_le_mul_right d.successes
    (show d.capacity+1 ≤ 2*(t*d.successes) by omega)
  have z := Nat.le_mul_of_pos_right (d.successes*d.successes) l.top
  have r := Nat.mul_le_mul_right t z
  rw [checkCalls]
  ring_nf at r q ⊢
  omega

theorem every_pay (h : Covers x d w c t) :
    every d t*d.successes ≤
      9200000*(checkCalls d*t)*(Nat.log 2 (d.side+1)+1) := by
  have r := capacity_pay h
  rw [checkCalls] at r ⊢
  unfold every Screen.fee
  ring_nf at r ⊢
  omega

end
end FastLDMI.Blocking.Tree.Tier.Wide
