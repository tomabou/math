import FastLDMI.Blocking.Pipe.Wide.Service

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

variable {y : Result (Swift.Solution d D K)}

theorem rounds_time (a : Covers x d k c t) (g : Feed u bal live k)
    (p : Swift.Report u live y out) :
    (rounds x u y.value).cost*d.bulk ≤
    130000000000*(tariff d c*Fuel.demand d (u.roots live out) out.size) := by
  let b := Fuel.demand d (u.roots live out) out.size
  have e : d.trail ≤ b := Nat.le_add_left _ _
  have v := e.trans (Nat.le_mul_of_pos_left b bal.top)
  have w := Nat.mul_le_mul_left (searches d.capacity) (Nat.mul_le_mul_left (2500000*c) v)
  have s := Nat.mul_le_mul_right d.levels ((pickup a).trans
    (Nat.le_mul_of_pos_right (tariff d c) (show 0 < b from (positive_trail bal).trans_le e)))
  have r := tenures a g.rank p g.toRoom
  apply (Nat.mul_le_mul_right_iff bal.top).mp
  unfold b at s w
  unfold Fuel.units at r
  unfold tariff at s ⊢
  ring_nf at r s w ⊢
  omega

theorem controller (a : Covers x d k c t) (g : Feed u bal live k)
    (l : d.capacity*k*d.bulk ≤ c*d.trail) (p : Swift.Report u live y out) :
    y.cost*d.bulk ≤ 2*10^24*tariff d c*Fuel.demand d (u.roots live out) out.size := by
  let b := Fuel.demand d (u.roots live out) out.size
  have e : d.trail ≤ b := Nat.le_add_left _ _
  have v := Nat.mul_le_mul_right b a.column.area
  have m := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d.capacity g.rank)).trans
    (l.trans (Nat.mul_le_mul_left _ e))
  have r : d.capacity*(b+u.table.pending.length)*d.bulk ≤ 2*c*b := by
    ring_nf at v m ⊢
    omega
  have f := Nat.mul_le_mul_left (10^24*searches d.capacity) r
  refine (Nat.mul_le_mul_right _ p.time).trans ?_
  unfold Swift.charges tariff
  unfold b at f
  ring_nf at f ⊢
  omega


end
end FastLDMI.Blocking.Tree.Tier.Wide
