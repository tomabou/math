import FastLDMI.Blocking.Pipe.Tier.Reserve

/-! Speculative growth and new column installation preserve committed credit and the private head. -/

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

namespace Ledger
open Front Rewind
variable {B₁ : Sq K d.capacity} {r : ℕ}

variable (q₀ : Panel axis g A θ x k p quota C y c₀ f s m report pay₀)
include q₀

theorem kept (lane : Fin d.levels) :
    (report.value.cache.pending lane).length = (y.diagonal.cache.pending lane).length := by
  rw [q₀.proof.cache]
  exact Wall.place_size _ _ _ _ _

theorem wealth (h : ℕ) :
    spent d C h f.finish.table report.value.cache = cost C h y :=
  money q₀.stage.agenda.extend.depth (kept q₀)

theorem carry (pre : Hold bal h a t y.cursor B A y.terms y.stack.path
    y.stack.table y.diagonal.cache)
    (m : Placed p b rr) (cap : b ≤ d.capacity) (u : elders y.stack.date y.stack.path rr) :
    Hold bal h a t f.finish.date B A y.terms rr f.finish.table report.value.cache := by
  have d₀ := q₀.stage
  have o := d₀.prior.resident.before
  have v : elders y.cursor y.stack.path rr := fun X n e => u _ n (e.trans_le o)
  have r := q₀.room
  unfold space at r
  refine ⟨Rewind.project q₀.plan.run d₀.prior.habitat (by simp only;omega) pre.origin,
    by rw [d₀.agenda.extend.depth];exact pre.filled,?_,?_,
    pre.now.forward m cap v Subset.rfl d₀.cursor ?_ ?_⟩
  · simpa only [rewind,List.length_drop,d₀.agenda.extend.depth] using pre.space
  · intro lane
    simpa only [bottom,List.length_drop,kept q₀] using pre.lanes lane
  · intro i j d
    rw [q₀.proof.cache]
    simp only [BandInput.fresh,Wall.fresh,packet]
    apply Front.placed
    rw [mem_ids d₀.cursor d₀.agenda.finish.le]
    omega
  intro i w j
  rw [q₀.proof.cache]
  simp only [BandInput.fresh,Wall.fresh,packet]
  exact Front.placed_zero _ _ _ _ _ _ _ (pre.now.late _ (d₀.cursor.trans w) _)


end Ledger

end
end FastLDMI.Blocking.Tree.Tier
