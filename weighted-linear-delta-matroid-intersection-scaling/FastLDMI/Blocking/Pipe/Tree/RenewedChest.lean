import FastLDMI.Blocking.Pipe.Tree.ShiftProof

/-! Shape of the new checkpoint on success, shared by runtime and semantic lemmas. -/

namespace FastLDMI.Blocking.Tree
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

def deliveredTo (y : Chest d K) (r : Authority d.capacity K) (P : SetOf d)
    (f : Forecast d.capacity K) (m : Archive.State d K) (rr : List (Group d.capacity K))
    (B : Sq K d.capacity) (b : ℕ) (z : Physical d.capacity K) : Chest d K :=
  ⟨⟨retained m.active P r.tag.path ++ rr,b,z⟩,B,y.terms \ P,m,f.finish.date⟩

def successState (θ : MM.Kernels) (x : Curve.Schedule) (bal : Curve.Balanced d)
    (y : Chest d K) (s : Sheet d.capacity) (f : Forecast d.capacity K) (ans : Answer d K)
    (r : Authority d.capacity K) (P : SetOf d) (z₁ : Physical d.capacity K)
    (rr : List (Group d.capacity K)) (B : Sq K d.capacity) (b : ℕ) (z₂ : Physical d.capacity K) :=
  deliveredTo y r P f (moving θ x bal y s f ans r P z₁).value rr B b z₂

def successCost (θ : MM.Kernels) (x : Curve.Schedule) (bal : Curve.Balanced d)
    (y : Chest d K) (s : Sheet d.capacity) (f : Forecast d.capacity K) (ans : Answer d K)
    (r : Authority d.capacity K) (P : SetOf d) (i j : Index d) (z₁ : Physical d.capacity K)
    (rr : List (Group d.capacity K)) (B : Sq K d.capacity) (b : ℕ) (z₂ : Physical d.capacity K)
    (a m : ℕ) :=
  winTime d.capacity (corners y.terms P r.left).cost a
    (flip θ d.globalRank f.finish.table (chosenSet y r P i j)).cost m
    (afterWin θ x bal y s f (packet y s f) ans r P (chosenPacket y r P i j) z₁ rr B b z₂).cost

end
end FastLDMI.Blocking.Tree
