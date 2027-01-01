import FastLDMI.Blocking.Pipe.Tier.DrainBound

/-! Entry includes construction of the first empty epoch mask and the copied node handles. -/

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

variable {gain fee count calls time check work vol : ℕ}

def makeLabel (d : Curve.Sizes) (c : ℕ) : Label d :=
  ⟨(writeSet (N:=d.capacity) []).value,0,0,c,c⟩

theorem makeLabel_eq (d : Curve.Sizes) (c : ℕ) : makeLabel d c = reset d c := by
  simp [makeLabel,reset,writeSet_value]

def initTime (d : Curve.Sizes) (A : Sq K d.capacity)
    (ll : List (Group d.capacity K)) (m n : ℕ) :=
  executeTime d A ll m n + fields 2+callWith 1+(writeSet (N:=d.capacity) []).cost+
    produce 5+produce 2+sendArgs 2

inductive Execute (δ : Latch (Index d)) (π : Plan) (axis : Axis (Index d)) (g : Index d → Index d)
    (θ : MM.Kernels) (x : Curve.Schedule) (k p : ℕ) (bal : Curve.Balanced d)
    (A : Sq K d.capacity) (S R : SetOf d) (G : ℕ) : SetOf d → ℕ → Prop
  | invoke {ll b z m T n} :
    Expand axis g A k R p (Physical.beginTable A).value ll b z m →
    Campaign δ π axis g θ x k bal ⟨entered d A S (pushAll [] ll).value z p b,makeLabel d p⟩ G T n →
    Execute δ π axis g θ x k p bal A S R G T (initTime d A ll m n)

theorem Execute.unique (u : Execute δ π axis g θ x k p bal A S R G T t)
    (v : Execute δ π axis g θ x k p bal A S R G U m) : T = U ∧ t = m := by
  cases u with
  | invoke a b =>
    cases v with
    | invoke e f =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a.same e
      obtain ⟨rfl,rfl⟩ := b.unique f
      exact ⟨rfl,rfl⟩

theorem init_price (bal : Curve.Balanced d)
    (e : Expanded axis g A A k p d.globalRank p R (Physical.beginTable A).value ll z₀ t) :
    initTime d A ll t n ≤ 2*foundation d.capacity k + n := by
  have u := writeSet_time (N:=d.capacity) []
  rw [List.length_nil] at u
  have v := e.start_price (n:=n) bal
  have t : 2000*(d.capacity+1) ≤ foundation d.capacity k := by
    unfold foundation
    exact Nat.mul_le_mul (Nat.le_add_left ..) (by nlinarith)
  unfold initTime
  scalar_charges

end Epoch

end
end FastLDMI.Blocking.Tree.Tier
