import FastLDMI.Blocking.Pipe.Tier.WidePacketTime

/-! Representation of the original table beneath the current list of updates.  Drawing fresh coordinates acts on the original and the current table simultaneously. -/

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

def underlying (w : Physical N K) : Physical N K :=
  ⟨⟨w.table.base,[]⟩,w.coeff⟩

theorem restore_all (z : Physical N K) :
    rewind z.table.pending.length z = underlying z := by simp [rewind,underlying]

structure Memory (α : Source d K) (δ : Latch (Index d)) (Q : SetOf d)
    (y : Chest d K) : Prop where
  origin : (underlying y.stack.table).Represents α.matrix
  count : y.stack.table.table.pending.length = (δ.trim Q).card
  diagonal : Wall.height y.diagonal.cache 0

theorem original (e : Memory α δ Q y) (a : Present g A k p bal y c₀) :
    Arrayed (underlying y.stack.table) α.matrix p d.globalRank :=
  ⟨a.habitat.array.originals,Nat.zero_le _,e.origin⟩

theorem projected (e : (underlying y.stack.table).Represents B)
    (a : Present g A k p bal y c₀)
    (j : Projected axis g A y.scratch k p d.globalRank quota 0 y.terms
      y.stack.path y.stack.date y.stack.table f t)
    (u : space y + 2*quota ≤ d.capacity) :
    (underlying f.finish.table).Represents B := by
  rw [← restore_all] at e ⊢
  rw [j.agenda.extend.depth]
  exact Rewind.project j.run a.habitat (by unfold space at u;simp only;omega) e

theorem drawn (v : Physical.Valid z₀ A pkt.index pkt.update)
    (r : z₁ = z₀.extend pkt.update) (o : (underlying z₀).Represents B) :
    (underlying z₁).Represents B := by
  subst z₁
  exact o

end Wide

end
end FastLDMI.Blocking.Tree.Tier
