import FastLDMI.Blocking.Pipe.Wide.Drain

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
  {N m n k b c t h q z ℓ C G L M a : ℕ} {ω : BandInput.Swift.Reader} {τ w : ℕ} {edge : Slots}
  {θ : MM.Kernels}
open Group Archive
variable {p quota : ℕ} {g : Index edge.area → Index edge.area} {A B : Sq K edge.area.capacity}
    {S T P H R U : SetOf edge.area} {s : Sheet edge.area.capacity} {f : Forecast edge.area.capacity K}
    {bal : Curve.Balanced edge.area} {c₀ : Archive.Context edge.area K} {m₀ : Archive.State edge.area K}
    {axis : Axis (Index edge.area)} {z₀ z₁ : Physical edge.area.capacity K} {ll rr : List (Group edge.area.capacity K)}
    {r₁ : Authority edge.area.capacity K} {u v i j : Index edge.area}

variable {y y₁ : Chest edge.area K} {z : PacketInput edge.area K} {D₀ : Table edge.area.capacity K}
    {F₀ : SetOf edge.area} {X : Group edge.area.capacity K} {items : List (Record edge.area.capacity K)}

variable {ans : Answer edge.area K} {report : Result (Answer edge.area K)} {move move₁ : Movement edge.area K}
    {parcel : Extract edge.area.capacity K} {m₁ : Archive.State edge.area K} {pkt : Physical.Packet K edge.area.capacity}
    {pay₀ : (packet y s f).Log (Archive.current (packet y s f))}

open Mosaic
variable {δ : Latch (Index edge.area)} {V : SetOf edge.area} {table table₀ : Local edge.area K} {c₁ : Archive.Context edge.area K}
variable {α : Epoch.Source edge.area K} {Q Q₁ Q₂ : SetOf edge.area} {r : ℕ} {z₂ : Physical edge.area.capacity K}
  {B₁ B₂ : Sq K edge.area.capacity} {D₁ D₂ : Movement edge.area K}
variable {gain fee count calls time check work vol : ℕ}

/-- Structural progress comes from the path reserve. The proof of the cost
bound is parametric in any width covering the final answer. -/
theorem campaign (sw : BandInput.Swift.Available ω)
    (env : Epoch.Sound α g δ p) (wallet : Budget edge θ C)
    (r : LastRule axis θ K G L)
    (s : Located α g δ k p bal A Q y c₀)
    (w : space y + 2*edge.area.trail*G ≤ edge.area.capacity) :
    ∃ T U gain time,
      Campaign δ ω axis g θ edge.tools k bal y Q G (T ∪ U) time ∧
      Response g A y.terms (zones y.stack.path) G T U gain ∧
      ∀ w ≥ width α δ (Q ∪ (T ∪ U)), Drain edge C k w L y c₀ time gain := by
  induction z : reserve y.stack.path using Nat.strong_induction_on generalizing y c₀ A G Q with
  | h n ih =>
    by_cases e : G = 0 ∨ y.stack.path = []
    · have f := last wallet.outer r s.now le_rfl e
      obtain ⟨j,h⟩ := f.1
      refine ⟨_,∅,j,_,by rw [union_empty];exact .stop e,h,?_⟩
      intro w₀ u
      have i := (width_full env s.history.block).trans ((width_mono env subset_union_left).trans u)
      exact Drain.last (last wallet.outer r s.now (s.memory.count.le.trans i) e).2
    obtain ⟨g₀,p₀⟩ := not_or.mp e
    have m := Nat.le_mul_of_pos_right (2*edge.area.trail) (Nat.pos_of_ne_zero g₀)
    obtain ⟨Y,j,u,b⟩ := segment axis sw env wallet s p₀ ((Nat.add_le_add_left m _).trans w)
    obtain ⟨B,c₁,t,d₁,f⟩ := b.renewed
    have x := b.flow
    have v : Y.gain ≤ G := x.small.trans (Nat.pos_of_ne_zero g₀)
    have m₀ := x.slots
    have e₀ : space Y.next + 2*edge.area.trail*(G-Y.gain) ≤ edge.area.capacity := by
      have k₀ := Nat.mul_le_mul_left (2*edge.area.trail) v
      rw [Nat.mul_sub];omega
    obtain ⟨D,E,k₀,n₀,q,l,d₀⟩ := ih _ (x.progress.trans_eq z)
      (r.mono (Nat.sub_le ..)) t e₀ rfl
    obtain ⟨T,U,a₀,_,o⟩ := d₁ _ _ _ _ l
    rw [Nat.sub_add_cancel v] at o
    have q₀ := Campaign.step (Q:=Q) g₀ p₀ u (by rw [joined_eq];exact q)
    rw [joined_eq,joined_eq] at q₀
    refine ⟨T,U,_,advanceTime j (11*edge.area.capacity+11) n₀ (11*edge.area.capacity+11),?_,o,?_⟩
    · rw [a₀];exact q₀
    intro w₀ s₀
    rw [a₀,←union_assoc] at s₀
    exact Drain.step x (t.now.resident.before.trans t.now.habitat.le)
      (f _ ((width_mono env subset_union_left).trans s₀)) (d₀ _ s₀)

end
end FastLDMI.Blocking.Tree.Tier.Wide
