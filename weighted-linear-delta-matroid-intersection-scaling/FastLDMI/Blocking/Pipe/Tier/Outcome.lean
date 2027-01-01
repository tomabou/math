import FastLDMI.Blocking.Pipe.Tier.Defer

/-! Runtime histories at successful return, including the exact meter case that paid for them. -/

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

structure Recorded (α : Source d K) (g : Index d → Index d) (δ : Latch (Index d))
    (π : Plan) (bal : Curve.Balanced d) (k p : ℕ) (y : Chest d K) (A : Sq K d.capacity)
    (c₀ : Archive.Context d K) (Q : SetOf d) (Z : State d K) : Prop where
  alike : ∃ z table, Z.node = Ledger.restore y z table
  result : ∃ B, Arms.Agree A B (y.terms ∪ zones y.stack.path) ∧ Present g B k p bal Z.node c₀ ∧
    Stable α g δ π bal B Q Z.node Z.epoch

inductive Case (π : Plan) (C : ℕ) (y : Chest d K) (e : Label d) (U : SetOf d)
    (w size : ℕ) : State d K → ℕ → Prop where
  | close {n} : π.limit ≤ w → n ≤ 300*(d.capacity+1) →
      Case π C y e U w size ⟨y,reset d y.cursor⟩ n
  | defer {n} : w < π.limit → n ≤ 300*(d.capacity+1) →
      Case π C y e U w size ⟨y,add e U w size⟩ n
  | group {Z n} : w < π.limit → 4*π.limit < size+e.load → Z.epoch.load ≤ 3*π.limit →
      Rearranged y (add e U w size) C Z →
      n ≤ replacementCost d C (size+e.load) (y.cursor-e.last) + 300*(d.capacity+1) →
      Case π C y e U w size Z n

theorem same_state (v : Present g A k p bal y c₀)
    (w : Stable α g δ π bal A Q y e) :
    Recorded α g δ π bal k p y A c₀ Q ⟨y,e⟩ :=
  ⟨⟨y.stack.table,y.diagonal.cache,rfl⟩,A,(fun _ _ _ _ => rfl),v,w⟩

theorem close_case (z : π.limit ≤ w) (y : Chest d K) (e : Label d) (U : SetOf d) (size : ℕ)
    (θ : MM.Kernels) (δ : Latch (Index d)) (x : Curve.Schedule) (bal : Curve.Balanced d)
    (s : Sheet d.capacity) (R S : SetOf d) :
    let r := wrap δ θ π x bal s R S y e U w size
    r.value = State.mk y (reset d y.cursor) ∧ r.cost ≤ 300*(d.capacity+1) := by
  have a := writeSet_time (N:=d.capacity) []
  rw [List.length_nil] at a
  simp only [wrap,if_pos z,reset,writeSet_value,List.toFinset_nil]
  exact ⟨trivial,by scalar_charges⟩


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
