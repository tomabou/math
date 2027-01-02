import NR15.Ride.Consume

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ride


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR53.Phase NR53.Substitute.Pool NR15.Boundary
variable {b a : Port.Book F} {K J Z : Selection t.pairs}

/-- A re-resolution at the old price, followed by a partial observation.
The physically charged distance is measured between the displays, even
when the optimum witnessing the old snapshot changes. -/
structure Woke (t : Stage F) (f : ℕ) (V : t.Snapshot) (X Y : Selection t.pairs)
    (W : t.Snapshot) (H : Selection t.pairs) : Prop where
  same : Same t V W
  old : Prepared t.array.matrix t.charge W
  agree : Y ∩ H = W.chosen ∩ H
  guard : Guard f X Y W.marks H

variable {H : Selection t.pairs} {U : t.Snapshot}
local notation "A" => t.array.matrix

theorem Woke.fresh (w : Woke t f V X Y W H) (x : Idle t V) : Idle t (observed W H) :=
  ⟨(w.same.idle x).pos,Exhausted.observe (w.same.idle x).empty w.old.valid (observe_align ..)⟩

theorem Woke.next (w : Woke t f V X Y W H)
    (wide : cutoff (radius t) < V.live.card)
    (tree : Tail.pending V ≤ 3 * V.live.card)
    (move : Shift A t.charge (observed W H) U d j)
    (ends : U.vertices < V.vertices ∨ cap (radius t) V.live.card ≤ d) :
    Next t f V X U Y (debit (radius t) V.live.card (distance X Y)) := by
  apply before (switch w.same w.old.valid)
  unfold Tail.pending at tree
  rw [w.same.nodes,w.same.live] at tree ends
  rw [w.same.live] at wide ⊢
  exact Mid.travel wide tree w.agree w.guard move ends

theorem Woke.take (w : Woke t f V X Y W H)
    (wide : cutoff (radius t) < V.live.card) (hf : 0 < f)
    (tree : Tail.pending V ≤ 3 * V.live.card)
    (move : Shift A t.charge (observed W H) U d j)
    (ready : Prepared A t.charge U) (win : Win t U Y b K) :
    Next t f V X (shadow t (trim t b) K) (Port.view t b).chosen
      (debit (radius t) V.live.card (distance X Y + distance Y (Port.view t b).chosen)) ∧
      Well t (trim t b) K := by
  apply cut
  · apply before (switch w.same w.old.valid)
    unfold Tail.pending at tree
    rw [w.same.nodes,w.same.live] at tree
    rw [w.same.live] at wide ⊢
    rw [win.result]
    exact Mid.take wide hf tree w.agree w.guard move win.paid win.strict win.agree
  · rw [win.result]
    exact chosen_after ready win.paid


end NR15.Ride
