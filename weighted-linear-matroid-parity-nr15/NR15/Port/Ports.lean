import NR15.Port.Core
import NR15.Chart.Spin
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}


variable {S₀ : Selection t.rows} {u : Data F}

/-- Information carried on the two outer boundaries of a middle period. -/
def Ready (t : Stage F) (X : t.Snapshot) (S₀ : Selection t.rows) (u : Data F) : Prop :=
  ∃ n : ℕ, ∃ _ : NeZero n, ∃ (e : Reprice.Task (Ordinary.Name t.pairs S₀) n)
    (c : Upper (Fin n)) (r ρ : Fin n → Fin n) (π τ : Fin n → ℤ) (s : Fin n → Bool)
    (Q : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Form F (Fin n → F)), ∃ a : Base t X S₀ u n e c r ρ π τ s Q A₀ A,
      Chart.Recorded t.array.matrix X.chosen ((layout e).restrict a.seats.sub) u.1.2.2.1.1.1 u.2.2.2.2

structure Last (F : Type) [Field F] [DecidableEq F] where
  t : Stage F
  X : t.Snapshot
  S₀ : Selection t.rows
  u : Data F
  ready : Ready t X S₀ u

open NR15.Mid

structure Ports (F : Type) [Field F] [DecidableEq F] (δ : ℝ) where
  start : Stage F → Digit.Frame F → Data F
  finish : Stage F → Data F → Digit.Frame F
  first : ∀ t x, Station.Trimmed t x (span t) → Ready t (t.read x) (t.read x).live (start t x)
  last : ∀ t X S₀ u, Ready t X S₀ u →
    Station.Trimmed t (finish t u) (span t) ∧ t.read (finish t u) = X
  d : ℕ
  q : ℕ
  kickoff : Paced F (fun w : Engine.First F => Engine.src w.t w.x)
    (fun w => start w.t w.x) (fun w => Mid.budget δ d 0 0 w.t) (fun w => w.t.limit q)
  landing : Paced F (fun w : Last F => Engine.packet w.t w.u)
    (fun w => Digit.bare (finish w.t w.u)) (fun w => Mid.budget δ d 0 0 w.t)
    (fun w => w.t.limit q)


end NR15.Port
