import FastLDMI.Blocking.Pipe.Tree.DrainBound

/-! Allocate the archive explicitly, one page per lane, together with an empty color palette and diagonal cache. -/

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

open Mosaic
variable {goal gain count calls time check work vol : ℕ} {c₁ : Archive.Context d K}

def clearArchive (d : Curve.Sizes) (K : Type) [Field K] :=
  let c := Wall.blank K d.capacity d.levels
  let p := tabulate (Bound.given d.levels) fun _ => Screen.blankPage d.side d.successes
  let e := writeSet (N:=d.capacity) []
  let a := tabulate (Bound.given d.capacity) fun i => Result.mk i (fetch1+produce 1)
  Result.mk (Archive.State.mk c.value p.value e.value a.value)
    (fields 10+callWith 3+c.cost+callWith 2+p.cost+formNode 0+callWith 1+e.cost+
      callWith 2+a.cost+produce 4)

def initialContext (S : SetOf d) (K : Type) [Field K] (p : ℕ) : Archive.Context d K :=
  ⟨⟨fun _ _ => 0,S,S,id⟩,S,horizon d p⟩

theorem clear_value (d : Curve.Sizes) (K : Type) [Field K] :
    (clearArchive d K).value =
      ⟨(Wall.blank K d.capacity d.levels).value,Archive.blank d,∅,id⟩ := by
  simp only [clearArchive,Screen.blankPage_eq,MM.tabulate_uniform,writeSet_value,List.toFinset_nil]
  rfl

theorem clear_price (a : Curve.Balanced d) :
    (clearArchive d K).cost ≤ 300*(d.capacity+1)^2 := by
  have u := Wall.blank_time K (positive_capacity a) (standard a)
  have v := writeSet_time (N:=d.capacity) []
  have w := ((Nat.le_mul_of_pos_left _ (standard a).positive).trans a.slabs.le)
  simp only [clearArchive,Screen.blankPage_eq,MM.tabulate_uniform,MM.loopCost,fields,callWith,
    sendArgs,formNode,produce,returnArgs,store1,fetch1,pass1]
  simp only [List.length_nil] at v
  ring_nf at v u ⊢
  rw [Nat.mul_comm d.levels d.side,a.slabs,show storeFields 0 = 0 by rfl]
  omega

end
end FastLDMI.Blocking.Tree
