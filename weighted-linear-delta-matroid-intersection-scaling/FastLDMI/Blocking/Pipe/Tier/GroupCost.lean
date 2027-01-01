import FastLDMI.Blocking.Pipe.Tier.Coins

/-! When uncommitted rank exceeds its guard, the drop in potential pays for recompression. -/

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

theorem reload_cost (u : 4*k ≤ 3*e.load) (C c : ℕ) :
    replacementCost d C e.load (c-e.last) + balance d C (reload e k c) c ≤
    balance d C e c + coin d C*d.globalRank := by
  have i := Nat.mul_le_mul_left (coin d C*d.localRank) u
  change coin d C*(d.globalRank+d.localRank*(e.load+(c-e.last))) + _ ≤ _
  simp only [balance,reload,Nat.sub_self]
  ring_nf at i ⊢
  omega

theorem reloaded_cost (a : Rearranged y e C Z) (u : 4*Z.epoch.load ≤ 3*e.load) :
    cash C Z + replacementCost d C e.load (y.cursor-e.last) ≤
    Ledger.cost C e.load y + balance d C e y.cursor + coin d C*d.globalRank := by
  obtain ⟨z,t,r⟩ := a.node
  have b : Z.node.cursor = y.cursor := r ▸ rfl
  unfold cash
  rw [a.spent,b,show balance d C Z.epoch y.cursor =
    balance d C (reload e Z.epoch.load y.cursor) y.cursor by rw [←a.tag]]
  have h := reload_cost u C y.cursor
  omega

end Epoch

end
end FastLDMI.Blocking.Tree.Tier
