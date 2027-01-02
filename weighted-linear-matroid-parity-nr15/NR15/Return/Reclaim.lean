import NR15.Return.Prefer
import NR53.InitLabPeriodExitAware
import NR53.ResetFull
import NR15.Chart.Resume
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

open NR53.Branched.Restart NR53.Branched.Restitch NR53.Skew
open NR53.Postorder NR53.Postorder.Split NR53.Wedge.Spin.Crop
variable {f g : Refill.File F} {a : Fin m ↪ Fin n} {i j₀ : Fin m}
  {c : Upper (Fin n)} {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {G K : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ : Replace.Packet F}
  {Z : Set (Fin n)} {z : Shelf F}

def reclaim (t : Stage F) (u : Data F) : Package F :=
  refolded (copy (order t u)) u.1.2.2.2.1

def finish (t : Stage F) (u : Data F) : Digit.Frame F :=
  ((u.2.1,u.2.2.1,attach t.pairs (reclaim t u)),u.2.2.2)

variable {S₀ : Selection t.rows} {u : Data F}
variable [NeZero n] {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
namespace Base
variable (v : Base t X S₀ u n e c r ρ π τ s Q A₀ K)
include v

theorem divided : Divided (copy (order t u)).1 u.1.2.2.2.1 :=
  v.stored.bound.sound.blocks

theorem stacked :
    Rebuilt t.array.matrix (markedCost t.charge X.marks) X.dual X.chosen X.live u.2.1 (reclaim t u) ∧
    Restitch.Priority (reclaim t u).1 (reclaim t u).1.width := by
  obtain ⟨m,η,i,y,k⟩ := v.place
  obtain ⟨γ,P₂,A₂,M,f,_⟩ := y.bridge k v.holds v.archive v.twin
  have g := Rescan.Period.Bound.ExitFile.priority f (v.preference y)
  exact ⟨(Rescan.Period.Bound.ExitFile.rebuilt f).refold v.divided,
    refolded_priority (U:=copy (order t u)) (S₀:=u.1.2.2.2.1) g⟩

theorem tracks (g : Chart.Recorded t.array.matrix X.chosen ((layout e).restrict v.seats.sub) u.1.2.2.1.1.1 u.2.2.2.2) :
    Chart.Tracks t.array.matrix X.chosen X.live (convert (reclaim t u)) u.2.2.2.2 := by
  unfold reclaim
  rw [refolded_eq]
  exact (g.locate (X:=(order t u)) v.holds v.location).patch _

end Base

end NR15.Port
