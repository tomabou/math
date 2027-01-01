import FastLDMI.Blocking.Pipe.Tree.Reset

/-! End-to-end tree-terminal program on the padded physical axis. The stack is built with an explicit push pass. -/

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

def executeTime (d : Curve.Sizes) (A : Sq K d.capacity)
    (ll : List (Group d.capacity K)) (expandTime campaignTime : ℕ) :=
  callWith 1+(Physical.beginTable A).cost+callWith 7+expandTime+fields 3+
    formNode 0+callWith 2+(pushAll [] ll).cost+callWith 1+(clearArchive d K).cost+
    produce 3+produce 5+callWith 8+campaignTime+produce 1

inductive Execute (axis : Axis (Index d)) (g : Index d → Index d)
    (θ : MM.Kernels) (x : Curve.Schedule) (k p : ℕ) (bal : Curve.Balanced d)
    (A : Sq K d.capacity) (S R : SetOf d) (G : ℕ) : SetOf d → ℕ → Prop
  | invoke {ll b z m T n} :
    Expand axis g A k R p (Physical.beginTable A).value ll b z m →
    Campaign axis g θ x k bal (entered d A S (pushAll [] ll).value z p b) G T n →
    Execute axis g θ x k p bal A S R G T (executeTime d A ll m n)

theorem Execute.unique (u : Execute axis g θ x k p bal A S R G T t)
    (v : Execute axis g θ x k p bal A S R G U m) : T = U ∧ t = m := by
  cases u with
  | invoke a b =>
    cases v with
    | invoke e f =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a.same e
      obtain ⟨rfl,rfl⟩ := b.unique f
      exact ⟨rfl,rfl⟩

def foundation (N k : ℕ) := (expense k+2000)*(N+1)^2

theorem Expanded.start_price (bal : Curve.Balanced d)
    (e : Expanded axis g A A k p d.globalRank p R (Physical.beginTable A).value ll z₀ t) :
    executeTime d A ll t n ≤ foundation d.capacity k + n := by
  have q : R.card ≤ d.capacity := by simpa using card_le_univ R
  have w := (mass_length ll).trans (e.total.le.trans q)
  have y := e.time.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right q 1))
  have m := (pushAll_eq [] ll).2
  have v := clear_price (K:=K) bal
  simp only [executeTime,Physical.beginTable_eq,MM.loopCost,callWith,sendArgs,fields,formNode,
    produce,returnArgs,storeFields,store1,pass1,fetch1,foundation]
  ring_nf at y v m ⊢
  omega

end
end FastLDMI.Blocking.Tree
