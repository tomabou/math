import Rank2.UniformForest.BudgetSource
import Rank2.UniformForest.BudgetDirectory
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

open OnlineFeed
variable {J T : Type}

variable {W : Memory m p}
open Charge

@[macro_inline] def sameAt (t : Scan.Frames m) (i : Fin m) :=
  (t.advice.get (t.ticket.get i).root).keep

theorem isSame {f : Scan.Frames m} (hd : Decoded D.H.draft f) (i : s.Y.nodes) :
    sameAt f (atRoot s.Y i) = Meter.same D.H i := by
  unfold Meter.same sameAt atRoot
  rw [hd.1,hd.2]

theorem newHome (v : Layout D.Z) (i : s.Y.nodes) :
    (v.physical.read (atRoot s.Y i)).owner = some (atRoot D.Z (D.home i)) :=
  v.valid.name (D.home i) _ ((Draft.carries D.o D.H.a).move i _ (s.Y.forest.tree i).mem)

@[macro_inline] def touchedBit (x : Layout s.Y) (v : Layout D.Z)
    (ch : Flags s.Y e.flight.changes) (f : Scan.Frames m) (i : Fin m) :=
  if ch.contains i then true else
    if sameAt f i then
      if (x.physical.read i).selected then
        !(v.physical.read ((v.physical.read i).owner.getD i)).selected
      else false
    else true

theorem markedBit (x : Layout s.Y) (v : Layout D.Z) (ch : Flags s.Y e.flight.changes)
    {f : Scan.Frames m} (hd : Decoded D.H.draft f) (i : s.Y.nodes) :
    touchedBit x v ch f (atRoot s.Y i) = true ↔ i ∈ queued D := by
  have hs : Meter.same D.H i = true ↔
      s.Y.forest.set i = D.Z.forest.set (D.home i) := Meter.same_iff _ _
  rw [touchedBit,isSame hd,x.valid.selected,newHome v]
  simp only [Option.getD_some,v.valid.selected]
  by_cases h : i ∈ e.flight.changes <;> cases hk : Meter.same D.H i <;>
    cases hl : s.Y.forest.selected i <;>
    simp [ch.valid,queued,touched,marked,growing,lost,h,← hs,hk,hl]

@[macro_inline] def interrupted (x : Layout s.Y) (v : Layout D.Z)
    (ch : Flags s.Y e.flight.changes) (f : Scan.Frames m)
    (hd : Decoded D.H.draft f) : Flags s.Y (queued D) :=
  ⟨touchedBit x v ch f, markedBit x v ch hd⟩

end Budget
end Rank2.UniformForest.Interior
