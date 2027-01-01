import FastLDMI.Blocking.Pipe.Wide.Meter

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
  {N m n k b c t h q z ℓ C G L M a : ℕ} {ω : BandInput.Swift.Reader} {τ w : ℕ} {edge : Slots}
  {θ : MM.Kernels}
open Group Archive
variable {p quota : ℕ} {g : Index edge.area → Index edge.area} {A B : Sq K edge.area.capacity}
    {S T P H R U : SetOf edge.area} {s : Sheet edge.area.capacity} {f : Forecast edge.area.capacity K}
    {bal : Curve.Balanced edge.area} {c₀ : Archive.Context edge.area K} {m₀ : Archive.State edge.area K}
    {axis : Axis (Index edge.area)} {z₀ z₁ : Physical edge.area.capacity K} {ll rr : List (Group edge.area.capacity K)}
    {r₁ : Authority edge.area.capacity K} {u v i j : Index edge.area}

variable {y y₁ : Chest edge.area K} {z : PacketInput edge.area K} {D₀ : Table edge.area.capacity K}
    {F₀ : SetOf edge.area} {X : Group edge.area.capacity K} {items : List (Record edge.area.capacity K)}

variable {ans : Answer edge.area K} {report : Result (Answer edge.area K)} {move move₁ : Movement edge.area K}
    {parcel : Extract edge.area.capacity K} {m₁ : Archive.State edge.area K} {pkt : Physical.Packet K edge.area.capacity}
    {pay₀ : (packet y s f).Log (Archive.current (packet y s f))}

open Mosaic
variable {δ : Latch (Index edge.area)} {V : SetOf edge.area} {table table₀ : Local edge.area K} {c₁ : Archive.Context edge.area K}
variable {α : Epoch.Source edge.area K} {Q Q₁ Q₂ : SetOf edge.area} {r : ℕ} {z₂ : Physical edge.area.capacity K}
  {B₁ B₂ : Sq K edge.area.capacity} {D₁ D₂ : Movement edge.area K}
variable {gain fee count calls time check work vol : ℕ}

theorem pointer_account (a : edge.Licensed C) (bal : Curve.Balanced edge.area)
    (w : ℕ) :
    refreshPay edge.area (edge.pointerFee C w) 20 2 ≤
      300000000 * searches edge.area.capacity * edge.fund C w := by
  let d := edge.area
  have e : d.side ≤ d.capacity :=
    (Nat.le_mul_of_pos_right _ bal.top).trans_eq bal.slabs
  have f : Nat.log 2 (d.side+1)+1 ≤ searches d.capacity :=
    Nat.add_le_add_right ((Nat.log_mono_right (by omega : d.side+1 ≤ d.capacity+2)).trans
      (Nat.log_le_clog _ _)) 1
  have m := Slots.pointers_paid a.toCapacity bal C w
  have i := Nat.mul_le_mul m f
  have x := m.trans (Nat.le_mul_of_pos_left _ (Fuel.search_pos d.capacity))
  unfold d at i x
  unfold refreshPay
  ring_nf at i x ⊢
  omega

theorem column_account (a : edge.Licensed C) (bal : Curve.Balanced edge.area)
    (z : c₀.frame.reserve = 0)
    (h : edge.area.trail*calls ≤ 5*edge.area.capacity)
    (p : work*edge.area.bulk ≤
      10^26*tariff edge.area (edge.columnFee C w)*allowanceFor c₀ y calls) :
    work ≤ 10^27*searches edge.area.capacity*edge.fund C w := by
  have v : allowanceFor c₀ y calls ≤ 10*edge.area.capacity := by
    rw [allowanceFor,z,mul_comm calls];omega
  have e : edge.area.bulk * columnCalls edge.area = edge.area.capacity := by
    unfold columnCalls
    rw [←bal.lines,←bal.grouped,←bal.batch]
    ring
  apply (Nat.mul_le_mul_right_iff bal.positive).mp
  refine p.trans ((Nat.mul_le_mul_left _ v).trans ?_)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Slots.columns_paid a.toCapacity bal C w)))
  unfold tariff
  conv_lhs => arg 2;arg 2;rw [←e]
  exact le_of_eq (by ring)

end
end FastLDMI.Blocking.Tree.Tier.Wide
