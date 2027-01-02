import NR15.Ages.Rule

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ages


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR15.Spine
variable {i : ℕ} {Z S : Type}

open NR15.Boundary NR15.Ride
local notation "R" => radius t
local notation "A" => t.array.matrix
variable {U : t.Snapshot} {H K : Selection t.pairs} {b : Port.Book F}

theorem RideTo.take (p : RideTo t V W U H d j)
    (g : cutoff R < V.live.card) (z : Tail.pending V ≤ 3*V.live.card)
    (ready : Prepared A t.charge U) (w : Win t U Y b K) :
    Tick t V (shadow t (trim t b) K)
      (distance V.marks U.marks + distance U.marks (Port.view t b).marks) ∧
      Well t (trim t b) K := by
  apply cut (Z:=(Port.view t b).marks)
  · change Next t 1 V V.marks (shadow t b K) (shadow t b K).marks
      (debit R V.live.card (distance V.marks U.marks + distance U.marks (shadow t b K).marks))
    apply before (switch p.same p.valid)
    unfold Tail.pending at z
    rw [p.same.nodes,p.same.live] at z
    rw [p.same.live] at g
    rw [p.same.live,p.same.marks,w.result]
    have e := (mask W.chosen W.marks H)
    dsimp only at e
    rw [show align W.chosen W.marks H = U.marks from p.shift.marks] at e
    have a := Mid.take g (by decide : 0 < 1) z e.1 e.2.1 p.shift w.paid w.strict
      (mask K U.marks (changed Y (Port.view t b).chosen)).2.2.1
    rw [show align K U.marks (changed Y (Port.view t b).chosen) =
      (consume U K (Port.view t b).live Y (Port.view t b).chosen).marks from rfl,actual] at a
    exact a
  · rw [w.result];exact chosen_after ready w.paid


end NR15.Ages
