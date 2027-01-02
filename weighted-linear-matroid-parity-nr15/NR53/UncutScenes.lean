import NR53.UncutPosted
import NR53.UncutSurface

/-! Without an external list of probes or deadlines, form the mathematical stream of actual held panels and clock replies used in the scan proof. -/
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

def heads (n : ℕ) (z : Cabinet F) := tab (0,0) n (topValues z)

def packet (a : Track F) (i : ℕ) :=
  let z := hopBack^[i] a.start
  (dock z.1.1 (a.frame i),heads a.wide z)
def instant (a : Track F) (p : Relay.Scan F) (i : ℕ) :=
  ((a.row p (i+1)).2.1,a.report p i)
def film (a : Track F) (p : Relay.Scan F) : Film F :=
  ((a.wide,a.capacity),(logFactor a.wide,a.ranking),a.packet,a.instant p)

theorem exhibits (x : Exposed a₃) (h : i₀ ≤ a₃.stops) :
    Exhibit (a₃.film p₁) i₀ (hopBack^[i₀] a₃.start) :=
  ⟨_,x.shown i₀ h,rfl⟩

theorem scenes (x : Exposed a₃) (e : Relay.Performs p₁ c₀) (h : i₀+k₀ ≤ a₃.stops) :
    Plays (a₃.film p₁) i₀ (hopBack^[i₀] a₃.start) (a₃.records p₁ i₀ k₀) := by
  induction k₀ generalizing i₀ with
  | zero => exact .done (exhibits x (by omega))
  | succ k ih =>
    have l : i₀ < a₃.stops := by omega
    rw [records]
    refine .step (exhibits x l.le) (fun _ t => tab_in _ _ t)
      (Prod.ext (x.result e l).1 rfl) ?_
    rw [← Function.iterate_succ_apply' hopBack i₀]
    exact ih (by omega)

theorem starts (x : Exposed a₃) (e : Relay.Performs p₁ c₀) :
    Plays (a₃.film p₁) 0 a₃.start (a₃.records p₁ 0 a₃.stops) ∧
    Dated a₃.start (a₃.records p₁ 0 a₃.stops) :=
  ⟨scenes x e (by omega),x.toSound.dated (i₀:=0) (k₀:=a₃.stops) e (by omega)⟩

theorem ends_on (x : Exposed a₃) (h : i₀ ≤ a₃.stops) :
    tick^[i₀] a₃.start = hopBack^[i₀] a₃.start := by
  induction i₀ with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
    exact ite_eq_right (positive_steps x.script i h).ne'

end Track

end Timeline

end Uncut

end NR53.Phys
