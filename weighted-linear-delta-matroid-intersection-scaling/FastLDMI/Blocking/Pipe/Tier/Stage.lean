import FastLDMI.Blocking.Pipe.Tier.PayHit

/-! Names for the actual intermediate results of the successful branch. -/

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
namespace Epoch
variable {B₀ B₁ B₂ : Sq K d.capacity} {z₂ z₃ : Physical d.capacity K}
    {Q Q₀ Q₁ J M₀ N₀ W T₀ S₀ : SetOf d} {r : ℕ}

variable {α : Source d K} {π : Plan} {e e₁ : Label d} {Y Z : State d K}

variable {D₁ D₂ : Step d K} {w : ℕ}

def painting (θ : MM.Kernels) (π : Plan) (bal : Curve.Balanced d)
    (y : Chest d K) (e : Label d) (s : Sheet d.capacity) (f : Forecast d.capacity K)
    (ans : Answer d K) (r : Authority d.capacity K) (P : SetOf d) (w : ℕ)
    (pkt : Physical.Packet K d.capacity) :=
  mural θ π bal e w f.finish.date f.finish.table ans.cache s (domain y.terms r.tag.path)
    (domain (y.terms \ P) (idle P r.tag.path)) y.terms pkt

def awarded (δ : Latch (Index d)) (θ : MM.Kernels) (π : Plan) (x : Curve.Schedule)
    (bal : Curve.Balanced d) (y : Chest d K) (e : Label d) (s : Sheet d.capacity)
    (f : Forecast d.capacity K) (ans : Answer d K) (r : Authority d.capacity K) (P : SetOf d)
    (i j : Index d) (w : ℕ) (z₁ : Physical d.capacity K) (pkt : Physical.Packet K d.capacity)
    (rr : List (Group d.capacity K)) (B : Sq K d.capacity) (b : ℕ) (z₂ : Physical d.capacity K) :=
  award δ θ π x bal y e s f (packet y s f) ans r P (chosenPacket y r P i j)
    w z₁ pkt rr B b z₂

end Epoch

end
end FastLDMI.Blocking.Tree.Tier
