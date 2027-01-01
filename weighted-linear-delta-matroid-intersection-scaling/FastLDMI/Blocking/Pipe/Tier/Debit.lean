import FastLDMI.Blocking.Pipe.Tier.Period

/-! The charge reported by the selected pivot branch, with no cost assigned to the untaken branch. -/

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

structure Debited (d : Curve.Sizes) (π : Plan)
    (δ : Latch (Index d)) (C p : ℕ) (e : Label d) (A : Sq K d.capacity)
    (Q U : SetOf d) (z₀ z₁ : Physical d.capacity K) (w : ℕ)
    (pkt : Physical.Packet K d.capacity) (time : ℕ) : Prop where
  weight : w = e.paid + (δ.fees U).card
  turn : Turn A δ (univ \ Q) U p d.globalRank z₀ z₁ pkt
  actual : pkt.size ≤ (δ.fees U).card + 2*d.globalRank
  pay : π.limit ≤ w →
    z₁.table.pending.length ≤ d.globalRank/2 ∧
    time + 2*potential C d.globalRank z₁ ≤
      2*potential C d.globalRank z₀ + 6500*C*(d.capacity*d.globalRank*pkt.size) +
      400*(d.capacity+1)
  defer : w < π.limit →
    z₁ = z₀.extend pkt.update ∧ pkt.size ≤ 3*π.limit ∧
    time ≤ 480000*C*(d.capacity*(d.globalRank+d.localRank*pkt.size)) + 400*(d.capacity+1)

theorem debited (a : Method d x θ C π M) (h : Short e π)
    (o : z₀.table.pending.length ≤ d.globalRank/2+e.load)
    (z : Arrayed z₀ A p d.globalRank) (x₀ : Alt A) (y : δ.Sound A (univ \ Q))
    (d₀ : U ⊆ univ \ Q) (u : (δ.trim U).Nonempty) (r : Reg A U) (b : Below p (δ.trim U))
    (m : (δ.trim U).card ≤ (δ.fees U).card+2*M) :
    let v := debit δ θ π x e z₀ U
    Debited d π δ C p e A Q U z₀ v.value.2.1 v.value.1 v.value.2.2 v.cost := by
  have l := a.cap
  have reg := (y.trim_ok x₀ d₀).mpr r
  have t := δ.clip_time U
  simp only [debit,δ.clip_value]
  split
  · rename_i g
    obtain ⟨j,v,c⟩ := Cash.paid a.budget.permit z x₀ reg b u
    refine ⟨rfl,turn y d₀ x₀ j,by rw [j.size];omega,fun _ => ⟨v,?_⟩,
      fun w => False.elim (w.not_ge g)⟩
    rw [j.size]
    scalar_charges
  · rename_i g
    have n := Nat.lt_of_not_ge g
    have v := a.reserve n
    have b₀ : (δ.trim U).card ≤ 3*π.limit := m.trans v.1
    have r₀ := (a.space h.amount b₀).1
    have j := Tall.flipped a.fast z x₀ u reg b (by omega)
    have i := Tall.batch_cost a.fast z.room u (by omega)
    have f := Nat.mul_le_mul_left (480000*C) (Nat.mul_le_mul_left d.capacity
      (Nat.add_le_add_left (Nat.mul_le_mul_right (δ.trim U).card v.2.2.2) d.globalRank))
    refine ⟨rfl,turn y d₀ x₀ j,by rw [j.size];omega,fun w => False.elim (g w),
      fun _ => ⟨Tall.append ..,by rw [j.size];exact b₀,?_⟩⟩
    rw [j.size]
    scalar_charges


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
