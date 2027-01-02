import NR15.Ride.Trim
import NR15.Ride.Quiet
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

local notation "A" => t.array.matrix
variable {H : Selection t.pairs}

theorem cut (e : Next t f V X (shadow t b K) Z m)
    (p : Prepared A t.charge (shadow t b K)) :
    Next t f V X (shadow t (trim t b) K) Z m ∧ Well t (trim t b) K := by
  refine ⟨after e ⟨action p,rfl,?_⟩, prepared p⟩
  exact Nat.add_le_add_right (smaller t b K) _

theorem observe (p : Prepared A t.charge V) (H : Selection t.pairs) :
    Prepared A t.charge (observed V H) :=
  ⟨Feasible.observe p.valid (observe_align ..),p.coherent,p.nested,p.enough⟩

theorem chosen_after (p : Prepared A t.charge V)
    (y : Tight A (markedCost t.charge V.marks) V.dual V.chosen V.live K S₀) :
    Prepared A t.charge (consume V K S₀ X Z) :=
  observe (V:=exchange V K S₀)
    ⟨p.valid.exchange y,p.coherent.restrict y.sub,p.nested,p.enough⟩ _

/-- The displayed basis agrees with the completion only on physical
flips. No equality is required in an unopened block. -/
structure Win (t : Stage F) (V : t.Snapshot) (X : Selection t.pairs)
    (b : Port.Book F) (K : Selection t.pairs) : Prop where
  paid : Tight t.array.matrix (markedCost t.charge V.marks) V.dual V.chosen V.live
    K (Port.view t b).live
  strict : (Port.view t b).live.card < V.live.card
  agree : let Z := (Port.view t b).chosen
          Z ∩ changed X Z = K ∩ changed X Z
  result : shadow t b K = consume V K (Port.view t b).live X (Port.view t b).chosen

theorem Win.direct (e : Win t V X b K)
    (wide : cutoff (radius t) < V.live.card) (hf : 0 < f)
    (tree : Tail.pending V ≤ 3 * V.live.card) (p : Prepared A t.charge V) :
    Next t f V X (shadow t (trim t b) K) (Port.view t b).chosen
      (debit (radius t) V.live.card (distance X (Port.view t b).chosen)) ∧
      Well t (trim t b) K := by
  apply cut
  · rw [e.result]
    exact Mid.direct wide hf tree e.paid e.strict e.agree
  · rw [e.result]
    exact chosen_after p e.paid


end NR15.Ride
