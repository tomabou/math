import FastLDMI.Blocking.Pipe.Wide.Reprice
import FastLDMI.Blocking.Pipe.Tree.PanelHit

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Tools} {ω : BandInput.Swift.Reader} {τ w : ℕ} {d : Curve.Sizes}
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
structure Panel (axis : Axis (Index d)) (g : Index d → Index d)
    (A : Sq K d.capacity) (ω : BandInput.Swift.Reader) (x : Tools) (bal : Curve.Balanced d)
    (k p quota w c' τ : ℕ)
    (y : Chest d K) (c : Archive.Context d K) (f : Forecast d.capacity K) (s : Sheet d.capacity)
    (t : ℕ) (report : Result (Answer d K)) (out : (packet y s f).Log (current (packet y s f))) :
    Prop where
  stage : Staged g A k p bal y c f s
  plan : Projected axis g A y.scratch k p d.globalRank quota 0 y.terms
    y.stack.path y.stack.date y.stack.table f t
  formed : (prepare y f).value = (s,packet y s f)
  overhead : (prepare y f).cost ≤ 600*d.capacity+300
  search : Wide.Period ω x bal (packet y s f) report
  proof : Session y.diagonal c (packet y s f) x bal w c' τ report out
  pending : y.stack.path ≠ []
  room : space y + 2*quota ≤ d.capacity

structure Hit (axis : Axis (Index d)) (g : Index d → Index d)
    (A : Sq K d.capacity) (ω : BandInput.Swift.Reader) (x : Tools) (bal : Curve.Balanced d)
    (k p quota w c' τ : ℕ)
    (y : Chest d K) (c : Archive.Context d K) (f : Forecast d.capacity K) (s : Sheet d.capacity)
    (t : ℕ) (report : Result (Answer d K)) (out : (packet y s f).Log (current (packet y s f)))
    (r : Authority d.capacity K) (P : SetOf d) (i j : Index d)
    (X : Group d.capacity K) (items : List (Record d.capacity K)) : Prop where
  panel : Panel axis g A ω x bal k p quota w c' τ y c f s t report out
  response : report.value.choice = some (Ticket.bid (packet y s f).raw r,P)
  grant : Grant (packet y s f) out r P
  won : WonAt (packet y s f) r P
  issued : r ∈ f.claims
  commit : Committed g A y.scratch k p d.globalRank y.terms y.stack.path y.stack.date
    s f.finish.table f.finish.date r
  context : Meeting s y.terms r.tag.path r.tag.date f.finish.date p items
    r.tag.left r.tag.right g A y.scratch k d.globalRank f.finish.table X
  first : Protect g A y.terms (zones y.stack.path) (zones (r.tag.path++[X]))
  indices : (corners y.terms P r.left).value = (i,j)
  picked : Drawn g A y.terms r.tag.path X r.tag.left r.tag.right (packet y s f).raw
    ((packet y s f).raw r.left) ((packet y s f).raw r.right) P i j

end
end FastLDMI.Blocking.Tree.Tier.Wide
