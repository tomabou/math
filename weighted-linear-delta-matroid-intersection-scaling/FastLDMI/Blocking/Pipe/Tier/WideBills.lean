import FastLDMI.Blocking.Pipe.Tier.WidePacket

/-! Bound both the newly accepted packet and the recomputation over all accepted axes. -/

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
open Epoch
namespace Wide
variable {B₀ B₁ B₂ : Sq K d.capacity} {z₂ z₃ : Physical d.capacity K}
    {Q Q₀ Q₁ J M₀ N₀ W T₀ S₀ : SetOf d} {r : ℕ}

variable {α : Source d K} {δ₀ : Latch (Index d)}

variable {edge : Slots} {w : ℕ}

theorem remake_cost (u : Sharp θ d.capacity a C)
    (n : (δ.trim Q).Nonempty) (y : Chest d K) :
    (remake δ θ Q y).cost ≤ 3500*C*(d.capacity*a*(δ.trim Q).card) := by
  have t := Shuttle.cost u (underlying y.stack.table) (Nat.zero_le _) n
  have r := δ.clip_time Q
  have p := card_pos.mpr n
  have q : (δ.trim Q).card ≤ d.capacity := by simpa using card_le_univ (δ.trim Q)
  have g : Sweep.Price θ K (δ.trim Q).card a C := u p q
  have b := (Nat.le_mul_of_pos_right d.capacity g.rate).trans
    ((Nat.le_mul_of_pos_right _ p).trans (Nat.le_mul_of_pos_left _ g.fixed))
  simp only [remake,δ.clip_value,underlying,List.length_nil,max_eq_right (Nat.zero_le _),
    callWith,fields,sendArgs,fetch1,store1,pass1,produce,returnArgs] at t ⊢
  ring_nf at t b ⊢
  omega

theorem packetize_cost (u : Sharp θ d.capacity a C) (x : Physical d.capacity K)
    (n : (δ.trim U).Nonempty) (l : x.table.pending.length ≤ d.capacity) :
    (packetize (d:=d) δ θ x U).cost ≤
      3500*C*(d.capacity*a*max x.table.pending.length (δ.trim U).card) := by
  have t := Shuttle.cost u x l n
  have r := δ.clip_time U
  have p := card_pos.mpr n
  have q : (δ.trim U).card ≤ d.capacity := by simpa using card_le_univ (δ.trim U)
  have g : Sweep.Price θ K (δ.trim U).card a C := u p q
  have v := p.trans_le (le_max_right x.table.pending.length (δ.trim U).card)
  have b := (Nat.le_mul_of_pos_right d.capacity g.rate).trans
    ((Nat.le_mul_of_pos_right _ v).trans (Nat.le_mul_of_pos_left _ g.fixed))
  simp only [packetize,δ.clip_value,callWith,fields,sendArgs,fetch1,store1,pass1,produce,returnArgs]
  ring_nf at t b ⊢
  omega

end Wide

end
end FastLDMI.Blocking.Tree.Tier
