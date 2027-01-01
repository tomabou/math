import FastLDMI.Blocking.Pipe.Tier.Pot

/-! Accounting agreement between physical pending length, projection queues, and settlement fees. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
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
    {pay₀ : (packet y s f).Log (current (packet y s f))}

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}

open Ledger Rewind
namespace Epoch
variable {B₀ B₁ B₂ : Sq K d.capacity} {z₂ z₃ : Physical d.capacity K}
    {Q Q₀ Q₁ J M₀ N₀ W T₀ S₀ : SetOf d} {r : ℕ}

variable {α : Source d K} {π : Plan} {e e₁ : Label d} {Y Z : State d K}

variable {D₁ D₂ : Step d K} {w : ℕ}

theorem frozen_price (a : h ≤ z₀.table.pending.length) (C : ℕ) :
    2*potential C d.globalRank z₀ = 2*potential C d.globalRank (rewind h z₀) +
      2000*C*(d.capacity*d.globalRank*h) := by
  unfold potential banked
  rw [rewind_size,show z₀.table.pending.length = (z₀.table.pending.length - h) + h by omega]
  rw [Nat.add_sub_cancel]
  ring

theorem immediate_price (a : Budget d x θ C) (u : h ≤ d.localRank) (k b : ℕ) :
    2000*C*(d.capacity*d.globalRank*h)+6500*C*(d.capacity*d.globalRank*k)+
      400*(d.capacity+1)+ paintCost d C h k b ≤ immediate d C h k b := by
  have v := Nat.mul_le_mul_left (d.capacity) (Nat.mul_le_mul_right b u)
  have p := a.rates.shape.localPos
  have z := Nat.mul_le_mul_left d.capacity (Nat.mul_le_mul_right b p)
  have w₁ := Nat.le_mul_of_pos_left (d.capacity*d.localRank) a.permit.charge
  have w₂ := Nat.le_mul_of_pos_left (d.capacity*(b*d.localRank)) a.permit.charge
  have w₃ := Nat.mul_le_mul_left d.capacity u
  have t := coin_basic a
  have i := Nat.le_mul_of_pos_right d.capacity p
  unfold immediate coin tariff paintCost at *
  ring_nf at v z w₁ w₂ w₃ t i ⊢
  omega

theorem cheap_price (a : Budget d x θ C) (k : ℕ) :
    480000*C*(d.capacity*(d.globalRank+d.localRank*k)) +
      400*(d.capacity+1)+ (1500*d.capacity*(k+1)+200) ≤ cheap d C k := by
  have t := coin_basic a
  have y := (Nat.mul_le_mul_right k (Nat.le_mul_of_pos_right d.capacity a.rates.shape.localPos)).trans
    (Nat.le_mul_of_pos_left _ a.permit.charge)
  unfold cheap coin at *
  ring_nf at t y ⊢
  omega


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
