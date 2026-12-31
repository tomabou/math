import Rank2.UniformForest.BudgetMask
import Rank2.UniformForest.Shaped
import Rank2.UniformForest.Arrange
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical

open OnlineMeter
namespace Budget
variable {e : Departure s} {D : Swing e}

open Meter RowDirectory
variable {H : Draft.Shape e.flight.ledger}
    {I : Type} {x : A K} {h : K → ℕ}

structure Origin (s : Lane m p) where
  start : Layout s.origin
  banked : Bits m
  listed : ∀ i, banked.get (atRoot s.origin i) = true ↔ i ∈ s.tracks.banked
  spent : ℕ
  count : spent = s.spent

structure Payment (H : Draft.Shape e.flight.ledger) where
  plan : Before.Plan m
  valid : Before.Arranged s.tracks e.flight.changes H.draft plan

@[macro_inline] def prepare (old : Origin s) (now : Layout s.Y)
    (changed : Flags s.Y e.flight.changes) (frames : Scan.Frames m) :
    Run (Before.Plan m) :=
  UniformDense.pass (fill fun i => .step (changed.contains i) 16)
    (fun a => Before.arrange ⟨old.start.physical,now.physical,old.banked,a,frames.ticket,frames.advice⟩)

abbrev cost (m : ℕ) := fillW m 16 + 4 + 640*(m+1)

theorem paid (old : Origin s) (now : Layout s.Y)
    (changed : Flags s.Y e.flight.changes) (frames : Scan.Frames m)
    (hd : Decoded H.draft frames) :
    Post (prepare old now changed frames) (cost m) 0
      (Before.Arranged s.tracks e.flight.changes H.draft) := by
  unfold prepare cost
  refine (fill_ok (f:=fun i => Run.step (changed.contains i) 16)
    (w:=16) (b:=0) (P:=fun i b => b=changed.contains i)
    fun _ => ⟨rfl,le_rfl,le_rfl⟩).pass (b':=0) ?_
  intro a ha
  refine Before.arrange_ok ⟨old.start.valid,now.valid,old.listed,?_,hd.1,fun r => hd.2 r⟩
  intro i
  exact (congrArg (· = true) (ha _)).to_iff.trans (changed.valid i)

@[macro_inline] def payment (old : Origin s) (now : Layout s.Y)
    (changed : Flags s.Y e.flight.changes) (frames : Scan.Frames m)
    (hd : Decoded H.draft frames) : Payment H :=
  ⟨_,(paid old now changed frames hd).val⟩

theorem quota (v : Payment H) (a : ℕ) (ha : a = s.spent)
    (u : ℕ) (hu : u=e.size) (b : ℕ) :
    decide (a+2*u+v.plan.extra.count 0 ≤ b) =
    decide (s.spent+2*e.size+(Link.extras H).card ≤ b) := by
  rw [ha,hu,v.valid.extra.number]

end Budget
end Rank2.UniformForest.Interior
