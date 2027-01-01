import FastLDMI.Blocking.Pipe.Tier.Outcome

/-! A single threshold comparison yields either a retained suffix or a compressed suffix. -/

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

theorem wrap_pending (u : w < π.limit) (y : Chest d K) (e : Label d) (U : SetOf d) (size : ℕ)
    (θ : MM.Kernels) (δ : Latch (Index d)) (x : Curve.Schedule) (bal : Curve.Balanced d)
    (s : Sheet d.capacity) (R S : SetOf d) :
    let r := wrap δ θ π x bal s R S y e U w size
    let j := add e U w size
    let next := squeeze δ θ π x bal s R S y j
    (j.load ≤ 4*π.limit → r.value = State.mk y j ∧ r.cost ≤ 300*(d.capacity+1)) ∧
    (4*π.limit < j.load → r.value = next.value ∧ r.cost ≤ next.cost + 300*(d.capacity+1)) := by
  simp only [wrap,if_neg u.not_ge,joined_eq,add]
  constructor
  · intro h
    rw [if_neg (not_lt.mpr h)]
    exact ⟨rfl,by simp only;scalar_charges⟩
  intro h
  rw [if_pos h]
  exact ⟨rfl,by simp only;scalar_charges⟩

theorem pending (env : Settings α g δ π p x θ C)
    (old : Present g A k p bal y c₀) (st : Begin α g Q A y.terms (zones y.stack.path))
    (l : w < π.limit) (h : Short e π) (u : n ≤ 3*π.limit)
    (hist : During α g δ bal A y Q (add e U w n))
    (sc : Scope s R y.terms S y.stack.path y.cursor (rewind (n+e.load) y.stack.table))
    (v : (δ.trim (e.mask ∪ U)).Nonempty) :
    let r := wrap δ θ π x bal s R S y e U w n
    Recorded α g δ π bal k p y A c₀ Q r.value ∧ Case π C y e U w n r.value r.cost := by
  obtain ⟨a,b⟩ := wrap_pending l y e U n θ δ x bal s R S
  let j := add e U w n
  by_cases t : j.load ≤ 4*π.limit
  · have m := a t
    simp only [m.1]
    exact ⟨same_state old ⟨st,hist,t,l.le⟩,.defer l m.2⟩
  have r := Nat.lt_of_not_ge t
  obtain ⟨k₀,c⟩ := b r
  have q := env.method
  have x₀ := env.source
  have w₀ : j.paid < π.limit := l
  have p₀ := squeezed x₀ q old st hist w₀ sc v
  have m : j.load ≤ 7*π.limit := by
    have := h.amount
    change n + e.load ≤ _
    omega
  have price := squeeze_cost x₀ q old st hist w₀ s R S m r v
  have z := p₀.load.le.trans (room x₀ q st hist w₀).1
  simp only [k₀]
  obtain ⟨B,g,m₁,h₀,h₁⟩ := p₀.next
  refine ⟨⟨p₀.node,B,g,m₁,h₀,h₁,⟨by omega,?_⟩⟩,
    .group l r z p₀.toRearranged (c.trans (Nat.add_le_add_right price _))⟩
  rw [p₀.tag]
  exact l.le


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
