import NR15.Boundary.Check
import NR15.Flag.Individual
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Boundary


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}

/-- The premise for the exceptional-width rule is a failed *complete*
search for a consumption at the current prices. -/
structure Idle (t : Stage F) (V : t.Snapshot) : Prop where
  pos : 0 < V.live.card
  empty : Exhausted t.array.matrix (markedCost t.charge V.marks) V.dual V.chosen V.live

variable (p : 0 < δ)

theorem Idle.waiting (g : Idle t (t.read x)) (a : Station.Trimmed t x (span t)) :
    Station.Waiting p t x (span t) := by
  refine ⟨a,g.pos,Bool.eq_false_iff.mpr ?_⟩
  intro h
  have y := g.empty _ _ (a.pass p g.pos false).changes
  have z := of_decide_eq_true h
  exact (congrArg card y).not_lt z

theorem Idle.frame (g : Idle t V) (a : Port.Ready t V S₀ u) :
    Station.Waiting p t (Port.finish t u) (span t) := by
  obtain ⟨m,rfl⟩ := Port.land a
  exact g.waiting p m

def short (p : 0 < δ) (t : Stage F) (x : Digit.Frame F) :=
  Station.moved p t x (radius t)

theorem trimmed (g : Station.Waiting p t x (span t)) :
    Station.Trimmed t (short p t x) (span t) :=
  g.final (radius_bound t).1 (radius_bound t).2.2

def Drop (t : Stage F) (V W : t.Snapshot) :=
  Action t.array.matrix t.charge V W ⟨0,0,0,0,1⟩

theorem shrink (g : Station.Waiting p t x (span t)) (e : Station.wide t x = true) :
    Drop t (t.read x) (t.read (short p t x)) := by
  obtain ⟨_,_,q⟩ := g.prepared.sites
  have a := g.after (radius_bound t).1 (radius_bound t).2.2
  change Consent.scarce t (Station.freshen t x) = true at e
  unfold Station.movedFrame Consent.land Consent.duration at a
  rw [ite_eq_left e] at a
  unfold short Station.moved Station.movedFrame Station.wide Consent.land Consent.duration
  rw [ite_eq_left e,e]
  exact (Station.wide_move p q e a).1

theorem extract {B : Counts} (z : Action t.array.matrix t.charge V W B) (y : B.special = 1) :
    W.valid t.array.matrix t.charge ∧ V.amount t.charge = W.amount t.charge ∧
    V.marks = W.marks ∧ W.live ⊆ V.live ∧ 8*W.vertices ≤ 7*V.vertices ∧ 0 < V.vertices := by
  cases z with
  | shrink v e m s l a => exact ⟨v,e,m,s,l,a⟩
  | _ => exact (Nat.zero_ne_one y).elim

theorem Drop.next (z : Drop t V W) (old : X.card ≤ f*radius t*radius t)
    (new : W.chosen.card ≤ f*radius t*radius t) :
    Mid.Next t f V X W W.chosen (radius t*radius t*radius t) := by
  obtain ⟨v,e,m,s,l,a⟩ := extract (t:=t) z rfl
  exact Mid.individual v e m s l a old new

theorem step (g : Idle t V) (a : Port.Ready t V S₀ u) (e : special t u.2 = true) :
    Drop t V (t.read (short p t (Port.finish t u))) ∧
    Station.Trimmed t (short p t (Port.finish t u)) (span t) := by
  have w := g.frame p a
  have y := shrink p w ((wide _ _).trans e)
  rw [(Port.land a).2] at y
  exact ⟨y,trimmed p w⟩


end NR15.Boundary
