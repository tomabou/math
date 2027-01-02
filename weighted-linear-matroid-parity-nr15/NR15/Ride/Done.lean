import NR15.Ride.Launch
import NR15.Ride.Wake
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

open Locations
local notation "A" => t.array.matrix
local notation "U₀" => shadow t b K
local notation "S" => Snapshot.live (shadow t b K)
local notation "D" => Snapshot.dual (shadow t b K)
local notation "W₀" => markedCost t.charge (Snapshot.marks (shadow t b K))
variable {G : Locations t.rows (tree t b).1 (count (tree t b)+1)}
  {φ : Fin (count (tree t b)+1) → ℕ} {M : ℕ}
variable {y : Digit.Tail}
local notation "V₁" => shadow t (land b y) K

variable {H : Selection t.pairs}
local notation "R" => radius t

/-- Failure at the new price precludes a newly available two-unit
augmentation. This is the only information needed from that search. -/
theorem Pass.blocked (p : Pass t b K G φ M d y) (v : Idle t V₁) :
    (V₁).vertices < (U₀).vertices ∨ M ≤ d := by
  rcases p.stop with e|h|⟨J,T,j,z⟩
  · exact Or.inr e.ge
  · exact Or.inl h
  · have a : T = S := v.empty J T j
    simp [a] at z

theorem Pass.travel (p : Pass t b K G φ (cap R V.live.card) d y)
    (q : Woke t f V X Y W H) (e : observed W H = U₀)
    (wide : cutoff R < V.live.card)
    (z : Tail.pending V ≤ 3*V.live.card) (v : Idle t V₁) :
    Next t f V X V₁ Y (debit R V.live.card (distance X Y)) := by
  have a := p.shift
  rw [← e] at a
  apply q.next wide z a
  have g := p.blocked v
  have eq : (U₀).vertices = V.vertices :=
    (congrArg Snapshot.vertices e.symm).trans q.same.nodes.symm
  rw [eq] at g
  exact g

theorem Pass.take (p : Pass t b K G φ M d y)
    (q : Woke t f V X Y W H) (e : observed W H = U₀)
    (wide : cutoff R < V.live.card) (hf : 0 < f)
    (z : Tail.pending V ≤ 3*V.live.card) (v : Win t V₁ Y a J) :
    Next t f V X (shadow t (trim t a) J) (Port.view t a).chosen
      (debit R V.live.card (distance X Y + distance Y (Port.view t a).chosen)) ∧
      Well t (trim t a) J := by
  have h := p.shift
  rw [← e] at h
  exact q.take wide hf z h p.well.prepared v

theorem block_transfer (s : Same t V W) (a : Idle t W) : Idle t V :=
  (Same.idle ⟨s.live.symm,s.amount.symm,s.marks.symm,s.nodes.symm,s.dual.symm⟩ a)


end NR15.Ride
