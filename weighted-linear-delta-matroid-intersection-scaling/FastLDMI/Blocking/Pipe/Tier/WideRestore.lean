import FastLDMI.Blocking.Pipe.Tier.WideAnchor

/-! Re-evaluating all selected coordinates from the original matrix preserves every still-active axis and the entire candidate archive. -/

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

theorem substitute (r : Present g A k p bal y c₀)
    (u : Epoch.Begin α g Q A y.terms (zones y.stack.path))
    (a : Turn α.matrix δ univ Q p d.globalRank (underlying y.stack.table) z₁ pkt) :
    let B := Patch.corrected α.matrix pkt
    let w := Ledger.restore y z₁ y.diagonal.cache
    Epoch.Begin α g Q B w.terms (zones w.stack.path) ∧ Present g B k p bal w c₀ ∧
    Arms.Agree A B (y.terms ∪ zones y.stack.path) := by
  have x := u.step.leftover a.step
  have e := x.sub u.free
  exact ⟨u.replace a.alt x,⟨Ledger.copy_habitat r.habitat a.alt e a.keep a.array,
    Ledger.copy_resident r.habitat e r.resident,r.ready,r.sources,r.future⟩,e⟩

def remake (δ : Latch (Index d)) (θ : MM.Kernels) (Q : SetOf d) (y : Chest d K) :=
  let t := δ.clip Q
  let u := underlying y.stack.table
  let v := Shuttle.batch θ u t.value.1
  let z := Ledger.restore y v.value.1 y.diagonal.cache
  Result.mk z (fields 5+fields 3+fields 2+fields 2+callWith 2+t.cost+fields 2+
    pass1+2*produce 2+callWith 3+v.cost+fields 2+fields 5+produce 5+produce 3+produce 5)

structure Recovered (α : Source d K) (δ : Latch (Index d)) (g : Index d → Index d)
    (k p : ℕ) (bal : Curve.Balanced d) (Q : SetOf d) (B : Sq K d.capacity) (y : Chest d K)
    (c : Archive.Context d K) (w : Chest d K) : Prop where
  edit : ∃ z, w = Ledger.restore y z y.diagonal.cache
  memory : Memory α δ Q w
  history : ∃ A, Epoch.Begin α g Q A w.terms (zones w.stack.path) ∧ Present g A k p bal w c ∧
    Arms.Agree B A (y.terms ∪ zones y.stack.path)

end Wide

end
end FastLDMI.Blocking.Tree.Tier
