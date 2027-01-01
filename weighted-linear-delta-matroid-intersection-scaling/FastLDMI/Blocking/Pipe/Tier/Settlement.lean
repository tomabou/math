import FastLDMI.Blocking.Pipe.Tier.GroupCost

/-! Unified cost of one successful epoch transition at any endpoint. -/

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

theorem resolve (a : Method d x θ C π M) (h : Short e π)
    (r : Case π C y₁ e U (e.paid+m) k Z n)
    (u : k ≤ m+2*M) (v : k ≤ U.card) (j : y.cursor ≤ y₁.cursor)
    (f : π.limit ≤ e.paid+m → t + Ledger.cost C 0 y₁ ≤
      Ledger.cost C e.load y + immediate d C e.load k (y₁.cursor-e.first))
    (l : e.paid+m < π.limit → t + Ledger.cost C (k+e.load) y₁ ≤
      Ledger.cost C e.load y + cheap d C k) :
    t+n+cash C Z ≤ cash C ⟨y,e⟩ +
      payment d C (lengthCharge π M) m U.card (y₁.cursor-y.cursor) := by
  have p := opening_bill a.budget j v e U (lengthCharge π M) m
  cases r with
  | close z i =>
    have q := closing_bill a.budget j ((Nat.add_le_add_left u _).trans (a.funds z h)) v
    simp only [cash,balance_zero,Nat.add_zero]
    have r := f z
    change t+n+Ledger.cost C 0 y₁ ≤ _
    omega
  | defer z i =>
    have r := l z
    simp only [cash]
    change t+n+(Ledger.cost C (k+e.load) y₁ + _) ≤ _
    omega
  | group z w m₀ b o =>
    have r := l z
    have i := reloaded_cost b (by change _ ≤ 3*(k+e.load);omega)
    change cash C Z + replacementCost d C (k+e.load) (y₁.cursor-e.last) ≤
      Ledger.cost C (k+e.load) y₁ + _ + _ at i
    change _ ≤ (Ledger.cost C e.load y + balance d C e y.cursor) + _
    omega

end Epoch

end
end FastLDMI.Blocking.Tree.Tier
