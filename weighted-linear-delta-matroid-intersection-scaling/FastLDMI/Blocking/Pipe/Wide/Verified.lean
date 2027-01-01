import FastLDMI.Blocking.Pipe.Wide.PerStep
import FastLDMI.Blocking.Pipe.Tier.Transfers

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

def Slots.successRate (edge : Slots) (C w : ℕ) := 13500*edge.grantOne C w

structure Paid (edge : Slots) (C k w : ℕ) (y y' : Chest d K) (c c' : Archive.Context d K)
    (time gain : ℕ) : Prop where
  total : ∃ diag vol,
    Invoice (edge.columnFee C w) (edge.pointerFee C w) y.diagonal y'.diagonal
      diag (y'.cursor-y.cursor) vol ∧
    vol+c'.frame.reserve ≤ c.frame.reserve+5*(y'.cursor-y.cursor) ∧
    time ≤ diag + edge.flowRate C k w*traffic y y' + edge.successRate C w*gain

structure Verified (edge : Slots) (C : ℕ) (α : Epoch.Source d K) (g : Index d → Index d)
    (δ : Latch (Index d)) (A : Sq K d.capacity) (Q : SetOf d)
    (k p quota : ℕ) (bal : Curve.Balanced d)
    (y : Chest d K) (c : Archive.Context d K) (u : Movement d K) (time : ℕ) : Prop where
  flow : Flow quota y u.next u.gain
  renewed : ∃ B c₁, Located α g δ k p bal B (Q ∪ u.used) u.next c₁ ∧
    Push g A y.terms (zones y.stack.path) B u.next.terms
      (zones u.next.stack.path) u.used u.gain ∧
    ∀ w ≥ width α δ (Q ∪ u.used), Paid edge C k w y u.next c c₁ time u.gain

theorem transfer {y₂ : Chest d K} (r : Recovered α δ g k p bal (Q ∪ U) B y₁ c₁ y₂)
    (m : Flow quota y y₁ 1)
    (e : Push g A y.terms (zones y.stack.path) B y₁.terms (zones y₁.stack.path) U 1)
    (o : ∀ w ≥ width α δ (Q ∪ U), Paid edge C k w y y₁ c₀ c₁ t 1) :
    Verified edge C α g δ A Q k p quota bal y c₀ ⟨y₂,U,1⟩ t := by
  obtain ⟨z₃,h⟩ := r.edit
  obtain ⟨H,b,s,q⟩ := r.history
  refine ⟨?_,H,c₁,⟨b,r.memory,s⟩,?_,?_⟩
  · simp only [h]
    exact ⟨m.small,m.monotone,m.progress,m.slots,m.money⟩
  · simp only [h]
    intro l X Y g u
    exact e l X Y g (response_transfer q.symm u)
  intro a b
  simp only [h]
  obtain ⟨l,u,i,j,z⟩ := (o a b).total
  exact ⟨⟨l,u,i,j,z⟩⟩


end
end FastLDMI.Blocking.Tree.Tier.Wide
