import FastLDMI.Blocking.Pipe.Tier.Return

/-! Exact restoration of both pending-list heights after the grouped replacement. -/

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

structure Rearranged (y : Chest d K) (e : Label d) (C : ℕ) (Z : State d K) : Prop where
  node : ∃ z table, Z.node = restore y z table
  tag : Z.epoch = reload e Z.epoch.load y.cursor
  spent : Ledger.cost C Z.epoch.load Z.node = Ledger.cost C e.load y

theorem physical (charge : Hold bal e.load e.first e.last y.cursor A B y.terms
    y.stack.path y.stack.table y.diagonal.cache)
    (r : (rewind e.load y.stack.table).Valid A pkt.index pkt.update)
    (w : z₁ = (rewind e.load y.stack.table).extend pkt.update)
    (s : Sheet d.capacity) (R S : SetOf d) (C : ℕ) :
    let x := (Front.retable (standard bal) y.diagonal.cache e.load (Front.bundleOf s R S pkt)
      e.last y.cursor).value
    Rearranged y e C ⟨restore y z₁ x,reload e pkt.size y.cursor⟩ ∧
    (rewind pkt.size z₁).Represents A ∧ pkt.size ≤ z₁.table.pending.length ∧
    (rewind pkt.size z₁).table.pending.length ≤ d.globalRank / 2 ∧
    Wall.height (Front.bottom x pkt.size) (d.localRank / 2) := by
  obtain ⟨m,t⟩ := rewind_update r w 0
  rw [Nat.add_zero,rewind_zero] at m
  refine ⟨⟨⟨_,_,rfl⟩,rfl,?_⟩,m.symm ▸ charge.origin,by omega,?_,?_⟩
  · simp only [Ledger.cost,Ledger.spent,reload,Ledger.restore,m,ledger_money]
  · rw [m]; exact charge.space
  · intro lane
    have h := charge.lanes lane
    simp only [Front.bottom,List.length_drop,ledger_size,Nat.add_sub_cancel_left] at h ⊢
    exact h

theorem height (charge : Hold bal e.load e.first e.last y.cursor A B y.terms
    y.stack.path y.stack.table y.diagonal.cache)
    (b : pkt.size ≤ d.localRank/2) (s : Sheet d.capacity) (R S : SetOf d) :
    Wall.height (Front.retable (standard bal) y.diagonal.cache e.load (Front.bundleOf s R S pkt)
      e.last y.cursor).value d.localRank := by
  intro lane
  have h := charge.lanes lane
  simp only [Front.bottom,List.length_drop,ledger_size] at h ⊢
  omega


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
