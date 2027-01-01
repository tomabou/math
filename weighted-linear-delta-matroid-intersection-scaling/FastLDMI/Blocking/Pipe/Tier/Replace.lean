import FastLDMI.Blocking.Pipe.Tier.Reload

/-! A replacement packet can stand for the whole uncommitted interval. -/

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

structure Replaced (α : Source d K) (g : Index d → Index d) (δ : Latch (Index d))
    (bal : Curve.Balanced d) (k p C : ℕ) (y : Chest d K) (e : Label d) (A : Sq K d.capacity)
    (c₀ : Archive.Context d K) (Q : SetOf d) (Z : State d K) : Prop extends Rearranged y e C Z where
  load : Z.epoch.load = (δ.trim e.mask).card
  next : ∃ B, Arms.Agree A B (y.terms ∪ zones y.stack.path) ∧ Present g B k p bal Z.node c₀ ∧
    Begin α g Q B Z.node.terms (zones Z.node.stack.path) ∧ During α g δ bal B Z.node Q Z.epoch

theorem replace_packet (pp : Partial α.matrix univ Q₀ A) (bl : Block g α.matrix α.single α.pairs Q₀)
    (f : Partial A (univ \ Q₀) e.mask B)
    (v : Hold bal e.load e.first e.last y.cursor A B y.terms y.stack.path y.stack.table y.diagonal.cache)
    (hist : Begin α g (Q₀ ∪ e.mask) B y.terms (zones y.stack.path))
    (old : Present g B k p bal y c₀)
    (sig : e.paid = (δ.fees e.mask).card) (p₂ : Scope s R y.terms S y.stack.path
      y.cursor (rewind e.load y.stack.table))
    (r : Turn A δ (univ \ Q₀) e.mask p d.globalRank (rewind e.load y.stack.table) z₁ pkt)
    (u : z₁ = (rewind e.load y.stack.table).extend pkt.update)
    (b : pkt.size ≤ d.localRank/2) (C : ℕ) :
    Replaced α g δ bal k p C y e B c₀ (Q₀ ∪ e.mask)
      ⟨Ledger.restore y z₁ (Front.retable (standard bal) y.diagonal.cache e.load
        (Front.bundleOf s R S pkt) e.last y.cursor).value, reload e pkt.size y.cursor⟩ := by
  have l := f.leftover r.step
  rw [←difference] at l
  have next := hist.replace r.alt l
  obtain ⟨a,h,j,w,t⟩ := physical v r.valid u s R S C
  have i := l.sub hist.free
  obtain ⟨m,now⟩ := Ledger.substitute old v.now p₂ r.valid i r.alt r.keep r.array rfl
    (height v b s R S)
  exact ⟨a,r.size,_,i,m,next,sig,_,_,bl,pp,r.step,rfl,h,j,w,t,now⟩


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
