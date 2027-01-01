import FastLDMI.Blocking.Pipe.Wide.UnitPrices
import FastLDMI.Blocking.Pipe.Tree.Reset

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
variable {α : Epoch.Source d K} {Q Q₁ Q₂ : SetOf d} {r : ℕ} {z₂ : Physical d.capacity K}
  {B₁ B₂ : Sq K d.capacity} {edge : Slots} {D₁ D₂ : Movement d K}
variable {gain fee count calls time check work vol : ℕ}

def initTime (d : Curve.Sizes) (A : Sq K d.capacity)
    (ll : List (Group d.capacity K)) (m n : ℕ) :=
  executeTime d A ll m n + sendArgs 3 + formNode 0 + callWith 1 +
    (writeSet (N:=d.capacity) []).cost

inductive Execute (δ : Latch (Index d)) (ω : BandInput.Swift.Reader)
    (axis : Axis (Index d)) (g : Index d → Index d)
    (θ : MM.Kernels) (x : Tools) (k p : ℕ) (bal : Curve.Balanced d)
    (A : Sq K d.capacity) (S R : SetOf d) (G : ℕ) : SetOf d → ℕ → Prop
  | invoke {ll b z m T n} :
    Expand axis g A k R p (Physical.beginTable A).value ll b z m →
    Campaign δ ω axis g θ x k bal (entered d A S (pushAll [] ll).value z p b)
      (writeSet (N:=d.capacity) []).value G T n →
    Execute δ ω axis g θ x k p bal A S R G T (initTime d A ll m n)

theorem Execute.unique (sw : BandInput.Swift.Available ω) (u : Execute δ ω axis g θ x k p bal A S R G T t)
    (v : Execute δ ω axis g θ x k p bal A S R G U m) : T = U ∧ t = m := by
  cases u with
  | invoke a b =>
    cases v with
    | invoke e f =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a.same e
      obtain ⟨rfl,rfl⟩ := b.unique sw f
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

theorem located_start (δ : Latch (Index d)) (bal : Curve.Balanced d)
    (w : ValidStart g α.matrix k p α.single α.pairs G)
    (e : Expanded axis g α.matrix α.matrix k p d.globalRank p α.pairs
      (Physical.beginTable α.matrix).value ll z₀ t) :
    Located α g δ k p bal α.matrix ∅
      (entered d α.matrix α.single ll z₀ p (p+α.pairs.card)) (initialContext α.single K p) := by
  have h := e.extend.depth.trans (Physical.beginTable_valid _).2.2
  refine ⟨?_,⟨?_,?_,?_⟩,(w.ready bal e).1⟩
  · change Epoch.Begin α g ∅ α.matrix α.single (zones ll)
    rw [←at_end e.march]
    exact Epoch.Begin.start g w.clean.alt
  · change (underlying z₀).Represents α.matrix
    rw [←restore_all,h,Rewind.rewind_zero]
    exact e.array.rep
  · simp [entered,h,Latch.trim]
  simp only [entered,clear_value]
  exact Wall.blank_height K _ _ _

end
end FastLDMI.Blocking.Tree.Tier.Wide
