import FastLDMI.Blocking.Pipe.Tree.DrainStep

/-! Strong induction on the physical reserve proves termination, maximality and a joint cost bound. -/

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

theorem Present.campaign (a : Budget d x θ C) (r : LastRule axis θ K G L)
    (h : Present g A k p a.rates.shape y c₀)
    (w : space y + 2*d.trail*G ≤ d.capacity) :
    ∃ T U gain time,
      Campaign axis g θ x k a.rates.shape y G (T ∪ U) time ∧
      Response g A y.terms (zones y.stack.path) G T U gain ∧
      Drain x C k L y c₀ time gain (T.card+U.card) := by
  induction z : reserve y.stack.path using Nat.strong_induction_on generalizing y c₀ A G with
  | h n ih =>
    by_cases e : G = 0 ∨ y.stack.path = []
    · obtain ⟨⟨m,s⟩,v⟩ := h.final a r e
      exact ⟨_,∅,_,_,by rw [union_empty];exact .stop e,s,Drain.last v⟩
    obtain ⟨g,p⟩ := not_or.mp e
    have m := Nat.le_mul_of_pos_right (2*d.trail) (Nat.pos_of_ne_zero g)
    obtain ⟨Y,j,u,b⟩ := h.run axis a p ((Nat.add_le_add_left m _).trans w)
    obtain ⟨B,c₁,t,d₁,f⟩ := b.renewed
    have x := b.flow
    have v : Y.gain ≤ G := x.small.trans (Nat.pos_of_ne_zero g)
    have m₀ := x.slots
    have e₀ : space Y.next + 2*d.trail*(G-Y.gain) ≤ d.capacity := by
      have y := Nat.mul_le_mul_left (2*d.trail) v
      rw [Nat.mul_sub];omega
    obtain ⟨D,E,k₀,t₀,q,s,d₀⟩ := ih _ (x.progress.trans_eq z)
      (r.mono (Nat.sub_le ..)) t e₀ rfl
    obtain ⟨T,U,a₀,l,o⟩ := d₁ _ _ _ _ s
    rw [Nat.sub_add_cancel v] at o
    have n := Campaign.step g p u q
    rw [joined_eq] at n
    refine ⟨T,U,_,advanceTime j t₀ (11*d.capacity+11),?_,o,?_⟩
    · rw [a₀]
      exact n
    rw [←l]
    exact d₀.step x (t.resident.before.trans t.habitat.le) f

end
end FastLDMI.Blocking.Tree
