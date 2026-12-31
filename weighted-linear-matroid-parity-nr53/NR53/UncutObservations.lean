import NR53.UncutDirect
import NR53.UncutRecorded

/-! Per-call projection of the scan theorem. The first scan uses one observation. The next scan uses the pocket, the old and new docks, old stack heads, elapsed time, and the tie report. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
namespace Track
variable {a₃ : Track F}
variable {g₃ : Device F}

def states (a : Track F) (i : ℕ) := hopBack^[i] a.start
def stored (a : Track F) (p : Relay.Scan F) (g : Device F) (i : ℕ) :=
  (reading g (a.film p) i).1
def advanceCost (a : Track F) (p : Relay.Scan F) (g : Device F) (i : ℕ) :=
  (readingStep g (a.film p) i).2 + 2
def beginCost (a : Track F) (p : Relay.Scan F) (g : Device F) :=
  (reading g (a.film p) 0).2
def stepArg (a : Track F) (p : Relay.Scan F) (g : Device F) (i : ℕ) :=
  stepArgs ((a.film p,i),a.stored p g i)

theorem state_next (a : Track F) (i : ℕ) : a.states (i+1) = hopBack (a.states i) :=
  Function.iterate_succ_apply' _ _ _

theorem first_direct (h : Direct g₃) :
    (g₃.first.run (firstArgs (a₃.film p₁))).1 = a₃.stored p₁ g₃ 0 ∧
    (g₃.first.run (firstArgs (a₃.film p₁))).2 ≤ a₃.beginCost p₁ g₃ := by
  rw [stored,beginCost,initial_eq]
  exact ⟨(h.first _).1,(h.first _).2.trans (Nat.le_succ _)⟩

theorem next_direct (h : Direct g₃) :
    (g₃.step.run (a₃.stepArg p₁ g₃ i₀)).1 = a₃.stored p₁ g₃ (i₀+1) ∧
    (g₃.step.run (a₃.stepArg p₁ g₃ i₀)).2 ≤ a₃.advanceCost p₁ g₃ i₀ := by
  have r := h.next ((a₃.film p₁,i₀),a₃.stored p₁ g₃ i₀)
  rw [stored,step_eq]
  exact ⟨r.1,r.2.trans (Nat.le_add_right _ _)⟩

theorem reconstructed (u : Recorded J a₃) (e : Relay.Performs p₁ c₀) (l : i₀ ≤ a₃.stops) :
    Denotes (a₃.states i₀) a₃.wide (a₃.stored p₁ g₃ i₀) :=
  (scans u.toExposed e u.entry g₃).1 i₀ l

theorem scan_total (u : Recorded J a₃) (e : Relay.Performs p₁ c₀) :
    a₃.beginCost p₁ g₃ +
      (∑ i ∈ Finset.range a₃.stops, a₃.advanceCost p₁ g₃ i) ≤ a₃.scanBill g₃ := by
  unfold beginCost advanceCost
  rw [← account_eq]
  exact (scans u.toExposed e u.entry g₃).2

end Track

end Timeline

end Uncut

end NR53.Phys
