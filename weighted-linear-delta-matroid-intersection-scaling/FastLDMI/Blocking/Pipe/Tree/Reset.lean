import FastLDMI.Blocking.Pipe.Tree.BlankState

/-! The initial reachability graph has only the active terminals and no ordinary columns. -/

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

theorem clear_ready (a : Curve.Balanced d) :
    Ready (clearArchive d K).value a (initialContext S K p) := by
  rw [clear_value]
  have noOrd : ∀ i ∈ S \ S, False := by simp
  refine ⟨?_,rfl,?_,?_,Or.inl rfl,Wall.blank_height K _ _ _,?_,?_⟩
  · simp [initialContext,Frame.rows]
  · exact ⟨⟨fun _ _ _ => rfl,Subset.rfl,fun _ _ _ i => (noOrd _ i).elim,
      fun _ i => (noOrd _ i).elim⟩,⟨fun _ i => (noOrd _ i).elim,fun _ i => (noOrd _ i).elim,
      fun _ i => (noOrd _ i).elim⟩⟩
  · exact ⟨Subset.rfl,Subset.rfl,fun _ i => (noOrd _ i).elim,fun _ i => (noOrd _ i).elim⟩
  · exact fun _ i => (noOrd _ i).elim
  · exact fun _ i => (noOrd _ i).elim

def entered (d : Curve.Sizes) (A : Sq K d.capacity) (S : SetOf d)
    (ll : List (Group d.capacity K)) (z : Physical d.capacity K) (p b : ℕ) : Chest d K :=
  ⟨⟨ll,b,z⟩,A,S,(clearArchive d K).value,p⟩

theorem entry_cash (z : Extends (Physical.beginTable A).value z₀ p) :
    EmptyCredit C (entered d A S ll z₀ p b) (initialContext S K p) := by
  have h := z.depth.trans (Physical.beginTable_valid _).2.2
  simp only [entered,clear_value]
  refine ⟨?_,rfl,?_⟩
  · simp [cash,bank,potential,banked,h,Wall.blank_capital]
  · simp [initialContext,Frame.reserve,Frame.rows,Memo.balance]

end
end FastLDMI.Blocking.Tree
