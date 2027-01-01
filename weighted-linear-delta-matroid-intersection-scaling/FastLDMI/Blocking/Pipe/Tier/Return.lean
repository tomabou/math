import FastLDMI.Blocking.Pipe.Tier.Squeeze

/-! Undoing list concatenation and reading the exact size of the retained suffix. -/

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

theorem rewind_update (d₀ : z₀.Valid A pkt.index pkt.update) (m : z₁ = z₀.extend pkt.update)
    (h : ℕ) : rewind (pkt.size+h) z₁ = rewind h z₀ ∧
      z₁.table.pending.length = pkt.size+z₀.table.pending.length := by
  rw [m]
  have b : pkt.size = pkt.update.terms.length := d₀.count.symm
  simp only [rewind,Physical.extend,Buffer.add,List.length_append,←b]
  rw [show pkt.size+h = pkt.update.terms.length+h by omega,List.drop_length_add_append]
  simp

theorem rewind_size (z : Physical d.capacity K) (h : ℕ) :
    (rewind h z).table.pending.length = z.table.pending.length - h := List.length_drop

theorem ledger_size (l : Mosaic.Layout d.side d.levels d.capacity)
    (table : Local d K) (h a b : ℕ) (s : Sheet d.capacity) (R S : SetOf d)
    (pkt : Physical.Packet K d.capacity) (i : Fin d.levels) :
    ((Front.retable l table h (Front.bundleOf s R S pkt) a b).value.pending i).length =
      pkt.size + ((table.pending i).length - h) := by
  rw [Front.retable_size,Front.bundleOf_size]

theorem ledger_money (l : Mosaic.Layout d.side d.levels d.capacity)
    (table : Local d K) (h a b C : ℕ) (s : Sheet d.capacity) (R S : SetOf d)
    (pkt : Physical.Packet K d.capacity) :
    Wall.capital C d.capacity d.globalRank
      (Front.bottom (Front.retable l table h (Front.bundleOf s R S pkt) a b).value pkt.size) =
    Wall.capital C d.capacity d.globalRank (Front.bottom table h) := by
  simpa only [Front.bundleOf_size] using
    Front.retable_cap l table h (Front.bundleOf s R S pkt) a b C d.globalRank


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
