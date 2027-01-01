import FastLDMI.Blocking.Pipe.Tier.DrainStep

/-! Disjoint occupied supports amortize paid exits of each compressed chain over the complete run. -/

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

theorem campaign (env : Settings α g δ π p x θ C)
    (r : LastRule axis θ K G L) (h : Present g A k p bal Y.node c₀)
    (s : Stable α g δ π bal A Q Y.node Y.epoch)
    (w : space Y.node + 2*d.trail*G ≤ d.capacity) :
    ∃ T U gain time,
      Campaign δ π axis g θ x k bal Y G (T ∪ U) time ∧
      Response g A Y.node.terms (zones Y.node.stack.path) G T U gain ∧
      Drain x C k L (lengthCharge π α.bound) Y c₀ time gain
        (δ.fees (T ∪ U)).card (T ∪ U).card := by
  induction z : reserve Y.node.stack.path using Nat.strong_induction_on generalizing Y c₀ A G Q with
  | h n ih =>
    by_cases e : G = 0 ∨ Y.node.stack.path = []
    · obtain ⟨⟨m,h₀⟩,v⟩ := h.final env.method.budget r e
      exact ⟨_,∅,_,_,by rw [union_empty];exact .stop e,h₀,Drain.last v⟩
    obtain ⟨g₀,p₀⟩ := not_or.mp e
    have m := Nat.le_mul_of_pos_right (2*d.trail) (Nat.pos_of_ne_zero g₀)
    obtain ⟨Z,j,u,b⟩ := run axis env h s p₀ ((Nat.add_le_add_left m _).trans w)
    obtain ⟨B,c₁,t,t₀,d₁,f⟩ := b.renewed
    have x := b.flow
    have v : Z.gain ≤ G := x.small.trans (Nat.pos_of_ne_zero g₀)
    have m₀ := x.slots
    have e₀ : space Z.next.node + 2*d.trail*(G-Z.gain) ≤ d.capacity := by
      have y := Nat.mul_le_mul_left (2*d.trail) v
      rw [Nat.mul_sub];omega
    obtain ⟨D,E,k₀,n₀,q,l,d₀⟩ := ih _ (x.progress.trans_eq z)
      (r.mono (Nat.sub_le ..)) t t₀ e₀ rfl
    obtain ⟨T,U,a₀,_,o⟩ := d₁ _ _ _ _ l
    rw [Nat.sub_add_cancel v] at o
    have n := Campaign.step g₀ p₀ u q
    rw [joined_eq] at n
    refine ⟨T,U,_,advanceTime j n₀ (11*d.capacity+11),?_,o,?_⟩
    · rw [a₀]
      exact n
    have w₀ : Disjoint Z.used (D ∪ E) := by
      apply disjoint_left.mpr
      intro i h m
      exact (mem_sdiff.mp (t₀.start.free ((union_subset_union l.terminals l.inside) m))).2
        (mem_union_right _ h)
    rw [a₀,fee_union δ w₀,card_union_of_disjoint w₀]
    exact d₀.step x (t.resident.before.trans t.habitat.le) f

end Epoch

end
end FastLDMI.Blocking.Tree.Tier
