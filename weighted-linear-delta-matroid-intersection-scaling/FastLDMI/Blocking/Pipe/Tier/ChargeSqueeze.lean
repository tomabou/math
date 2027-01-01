import FastLDMI.Blocking.Pipe.Tier.BillSqueeze

/-! All counted terms of the grouped recomputation fit the replacement price. -/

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

variable (initial : Sound α g δ p) (method : Method d x θ C π α.bound)
    (old : Present g B k p bal y c₀)
    (hist : Begin α g Q B y.terms (zones y.stack.path))
    (last : During α g δ bal B y Q e)
    (short : e.paid < π.limit)
include initial method old hist last short

theorem squeeze_cost (s : Sheet d.capacity) (R S : SetOf d) (u : e.load ≤ 7*π.limit)
    (o : 4*π.limit < e.load) (n : (δ.trim e.mask).Nonempty) :
    (squeeze δ θ π x bal s R S y e).cost ≤ replacementCost d C e.load (y.cursor-e.last) := by
  obtain ⟨b,h⟩ := room initial method hist last short
  have j : (rewind e.load y.stack.table).table.pending.length ≤ d.globalRank := by
    rw [rewind_size]
    exact (Nat.sub_le ..).trans old.habitat.array.room
  have p := Tall.batch_cost method.fast j n
    (by have := method.room;have := bal.rank;omega)
  let m := Tall.batch θ π.seed x.base π.quarter (rewind e.load y.stack.table) (δ.trim e.mask)
  have t : m.value.2.size = (δ.trim e.mask).card := by
    have k := (MM.Schur.compact_chosen (flags (δ.trim e.mask)).value).card
    rw [flags_value] at k
    exact k
  have f := (Front.delivered method.budget.permit.positive (standard bal) y.diagonal.cache e.load
    last.ages.2 (old.resident.before.trans old.habitat.le) s R S m.value.2).2
  rw [t] at f
  have y₀ := peel_eq y.stack.table e.load
  refine le_trans ?_ (fee_replace method h u o b p f y₀.2 (δ.clip_time e.mask))
  simp only [squeeze,y₀.1,δ.clip_value,m]
  scalar_charges


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
