import FastLDMI.Blocking.Pipe.Tier.Mural

/-! Immediate local visibility of an uncommitted product. -/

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
    {pay₀ : (packet y s f).Log (current (packet y s f))}

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}

open Ledger Rewind
namespace Epoch
variable {B₀ B₁ B₂ : Sq K d.capacity} {z₂ z₃ : Physical d.capacity K}
    {Q Q₀ Q₁ J M₀ N₀ W T₀ S₀ : SetOf d} {r : ℕ}

variable {α : Source d K} {π : Plan} {e e₁ : Label d} {Y Z : State d K}

variable {D₁ D₂ : Step d K} {w : ℕ}

theorem mural_short (a : Method d x θ C π M)
    (d₀ : Wall.height (Front.bottom table₀ e.load) (d.localRank/2))
    (u : Short e π) (y : pkt.size ≤ 3*π.limit)
    (g : w < π.limit) (bal : Curve.Balanced d) (c : ℕ) (z₀ : Physical d.capacity K)
    (s : Sheet d.capacity) (T R S : SetOf d) :
    let r := mural θ π bal e w c z₀ table₀ s T R S pkt
    Listed π C bal e w c table₀ r.value s R S pkt r.cost := by
  have v := (a.space u.amount y).2
  obtain ⟨h,r⟩ := Front.dispatch a.budget.permit.positive (standard bal) table₀ s R S pkt
  simp only [mural,if_neg g.not_ge,h]
  refine ⟨⟨?_,?_⟩,fun e => False.elim (g.not_ge e),fun _ => ⟨rfl,?_⟩⟩
  · intro i
    have t := d₀ i
    simp only [Front.bottom,List.length_drop,Front.lift,List.length_append,Front.bundleOf_size] at t ⊢
    omega
  · intro j _ i _ _ _
    rw [Front.lift_cell,Front.bundleOf_value]
  scalar_charges


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
