import NR15.Ages.Mask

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

theorem direct (w : Win t V X b K)
    (v : Prepared A t.charge V) (g : cutoff R < V.live.card)
    (z : Tail.pending V ≤ 3*V.live.card) :
    let B := trim t b
    Tick t V (shadow t B K) (distance V.marks (Port.view t b).marks) ∧ Well t B K := by
  apply cut (Z:=(Port.view t b).marks)
  · change Next t 1 V V.marks (shadow t b K) (shadow t b K).marks
      (debit R V.live.card (distance V.marks (shadow t b K).marks))
    rw [w.result]
    have p := Mid.direct (t:=t) (X:=V.marks) (f:=1) g (by decide) z w.paid w.strict
      (mask K V.marks (changed X (Port.view t b).chosen)).2.2.1
    rw [show align K V.marks (changed X (Port.view t b).chosen) =
      (consume V K (Port.view t b).live X (Port.view t b).chosen).marks from rfl,actual] at p
    exact p
  · rw [w.result];exact chosen_after v w.paid

/-- The completion can change first, at the old price, before the
chosen subset of pairs is observed. -/
structure RideTo (t : Stage F) (V W U : t.Snapshot) (H : Selection t.pairs)
    (d j : ℕ) : Prop where
  same : Same t V W
  valid : W.valid t.array.matrix t.charge
  shift : Shift t.array.matrix t.charge (observed W H) U d j

theorem RideTo.ride (p : RideTo t V W U H d j)
    (g : cutoff R < V.live.card) (z : Tail.pending V ≤ 3*V.live.card)
    (stop : U.vertices < V.vertices ∨ cap R V.live.card ≤ d) :
    Tick t V U (distance V.marks U.marks) := by
  have e := (mask W.chosen W.marks H)
  unfold Tick
  apply before (switch p.same p.valid)
  unfold Tail.pending at z
  rw [p.same.nodes,p.same.live] at z stop
  rw [p.same.live] at g
  rw [p.same.live,p.same.marks,←p.shift.marks]
  exact Mid.travel g z e.1 e.2.1 p.shift stop


end NR15.Ages
