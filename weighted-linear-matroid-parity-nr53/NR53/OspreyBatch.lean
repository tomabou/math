import NR53.IbisInput
import NR53.EditCountTheorem

/-! The syntactic entry and exit batches are the exact inputs of the measured board programs, for every correct reference control. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}
open Reserve.Strand
variable {π₆ : Alarm.Plan} {r₁ s₁ : Mem F} {u₆ : Shears F}
  {v₈ : Continuation F} {b₅ : Reserve.Shelf} {z₆ : Finset (Fin n)}
open Pulse.Journal EchoCheck
variable {c₇ : PriceIndex} {p₇ : PriceClock} {ζ₇ : Held.Frame F} {σ₇ : Stream.Stamp}
  {I : Type*} {T : I → ℝ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
  {δ₈ : ℕ} {z₁ : Ids} {f₁ : Mem F}
open Phys.Uncut.Timeline.Track SparseKeys
variable {Y Z : Type} {d₉ : Ids} {θ : Finset ℕ} {χ : Fin n → Prop}
  {a₉ : X} {test₉ : X → ℕ → Bool} {read₉ : X → ℕ → Y}
  {zero₉ : Y} {fb₉ : Mem Y}
open Held.Online.Flex.Mass
variable {fine coarse : Fin n → Fin n} {l₁ l₂ p₁ p₂ : Mem ℕ} {c₁ : Fin n → F}
  {f₅ : Held.Offset F} {pr : Mem (Pile F)} {γ₁ : Filing} {j₉ : Mem ℕ}
  {φ₁ : X → ℕ → F}
variable {q₅ : Pocket F} {t₉ : Mem (ℕ × F)} {r₆ : Held.Frame F}
  {j₁ : Ids}
open Phys.Uncut.Timeline
variable {a₄ : Track F} {ι₄ : Issuer F} {π₄ : Alarm.Relay.Scan F} {g₄ : Device F}
  {U₄ H₄ : Type} [Fintype U₄] {D₄ : Family F (Fin a₄.wide) U₄} {R₄ : Hubs D₄ H₄}
  {P₄ : H₄ → FamilyOut F (Fin a₄.wide)} {w₄ : Look R₄ (a₄.states j) P₄}
  {ρ₄ : Fin a₄.wide → ℕ}

theorem first_exact (p : Timeline.Recorded ι₄ a₄) (b : Alarm.Relay.Performs π₄ k)
    (t : j < a₄.stops) (g : Device F)
    (a : Carries w₄ level₀ base₀ ρ₄ T₀ v₇) (q : ShearsFor w₄ u₆)
    (e : Marked w₄ d₉) :
    enteringEdits (entryBatch a₄.wide d₉ v₇ u₆) = a₄.approach π₄ g j :=
  entering_spec a q e (reconstructed (g₃:=g) p b t.le) (a₄.frame j)

theorem second_exact (p : Timeline.Recorded ι₄ a₄) (b : Alarm.Relay.Performs π₄ k)
    (t : j < a₄.stops) (g : Device F)
    (a : Carries w₄ level₀ base₀ ρ₄ T₀ v₇) (q : Releases w₄ d₉)
    (u : ReadsCoeff w₄ pr) :
    leavingEdits (exitBatch a₄.wide d₉ v₇
      (hopBack (a₄.states j)).1.1.1.1.2.1 pr) = a₄.retreat π₄ g j := by
  rw [Timeline.Track.retreat,afterEdits,labelsOut,stateLabels,state_next]
  have r : ∀ i : Fin a₄.wide, heads a₄.wide (a₄.states j) i.val =
      topValues (a₄.states j) i.val := fun i => tab_in _ _ i.isLt
  exact leaving_spec a q u (reconstructed (g₃:=g) p b t.le) (a₄.frame j) r

end NR53.Front.Look.ScanEnv
