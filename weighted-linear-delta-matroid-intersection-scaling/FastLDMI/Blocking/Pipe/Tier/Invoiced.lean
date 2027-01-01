import FastLDMI.Blocking.Pipe.Tier.Tax

/-! Joint accounting for a period of the augmented algorithm. -/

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
    {pay₀ : (packet y s f).Log (Archive.current (packet y s f))}

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}

open Ledger Rewind
namespace Epoch
variable {B₀ B₁ B₂ : Sq K d.capacity} {z₂ z₃ : Physical d.capacity K}
    {Q Q₀ Q₁ J M₀ N₀ W T₀ S₀ : SetOf d} {r : ℕ}

variable {α : Source d K} {π : Plan} {e e₁ : Label d} {Y Z : State d K}

variable {D₁ D₂ : Step d K} {w : ℕ}

structure Invoiced (x : Curve.Schedule) (C k M : ℕ) (Y Z : State d K)
    (c c₁ : Archive.Context d K) (time gain fee count : ℕ) : Prop where
  total : ∃ diag vol,
    Combine.Invoice x C Y.node.diagonal Z.node.diagonal diag (Z.node.cursor-Y.node.cursor) vol ∧
    vol+c₁.frame.reserve ≤ c.frame.reserve+5*(Z.node.cursor-Y.node.cursor) ∧
    time+cash C Z ≤ diag + cash C Y +
      3*volumePrice C k d.capacity*traffic Y.node Z.node +
      tax d C M gain fee count (Z.node.cursor-Y.node.cursor)

structure Verified (α : Source d K) (g : Index d → Index d) (δ : Latch (Index d))
    (π : Plan) (A : Sq K d.capacity) (Q : SetOf d)
    (x : Curve.Schedule) (C k p quota : ℕ) (bal : Curve.Balanced d)
    (Y : State d K) (c : Archive.Context d K) (u : Step d K) (time : ℕ) : Prop where
  flow : Flow quota Y.node u.next.node u.gain
  renewed : ∃ B c₁, Present g B k p bal u.next.node c₁ ∧
    Stable α g δ π bal B (Q ∪ u.used) u.next.node u.next.epoch ∧
    Push g A Y.node.terms (zones Y.node.stack.path) B u.next.node.terms
      (zones u.next.node.stack.path) u.used u.gain ∧
    Invoiced x C k (lengthCharge π α.bound) Y u.next c c₁ time u.gain
      (δ.fees u.used).card u.used.card

theorem run_cost {prep ansTime dt mt wt v₀ resumeTime jobs diag past price old new M
    labels used z : ℕ}
    (a : t ≤ costRate k d.capacity * (past+1))
    (b : prep ≤ 600*d.capacity + 300)
    (u : past+1 ≤ price) (w : jobs+1 ≤ price)
    (i : ansTime+resumeTime ≤ diag)
    (m₀ : m ≤ Work.rate C k d.capacity d.globalRank h * jobs + rebuildNil)
    (j : Work.rate C k d.capacity d.globalRank h * jobs ≤ 3*repairFee C k d.capacity*jobs +
      2000*C*(d.capacity*d.globalRank*labels))
    (l : n ≤ recoveryRate k d.capacity*(1+jobs))
    (p : v₀ ≤ mt+resumeTime+wt+2000*(d.capacity+1))
    (e : dt+mt+wt+new ≤ old + payment d C M labels used past)
    (q : z ≤ 50*d.capacity+200) :
    shiftCost t prep ansTime (winCost z n dt m v₀)+new ≤
      diag + old + 3*volumePrice C k d.capacity*price + tax d C M 1 labels used past := by
  have v := Nat.mul_le_mul_left 3 (price_split (C:=C) (k:=k) (N:=d.capacity)
    (by omega : 0 < price) u w)
  have h := tax_paid d C M labels used past
  have r : rebuildNil ≤ 100 := by decide
  rw [Nat.add_comm 1] at l
  rw [Nat.mul_assoc 3 (repairFee ..)] at j
  rw [Nat.mul_assoc 3 (volumePrice ..)]
  unfold shiftCost winCost
  scalar_charges

end Epoch

end
end FastLDMI.Blocking.Tree.Tier
