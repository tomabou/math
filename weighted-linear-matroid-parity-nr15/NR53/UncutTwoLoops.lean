import NR53.UncutBoardStep
import NR53.UncutSegments

/-! Specialize the compiled segment loop to the charged request and resume tapes, using the first panel to perform the intervening clock test. -/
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
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

theorem run_before (d : 0 < δ) (e : Relay.Performs p₁ c₀) (v : ∀ i, Recorded J (A₃ i))
    (l : ∀ i, j₃ i < (A₃ i).stops) (g : Device F) :
    Paid F (fun i => (A₃ i).batch ((A₃ i).pos (j₃ i)) (J.request.run ((A₃ i).frontArg p₁ g (j₃ i))).1)
      (fun i => (A₃ i).desk ((A₃ i).middle (j₃ i)))
      (fun i => (A₃ i).frontCost δ (j₃ i)) :=
  board_loop d (fun i => (v i).toSound) (fun i => in_front (l i)) (fun i => front_segment (v i) e (l i) g)

theorem mid_next (a : Track F) (i : ℕ) : a.middle i + a.length = a.pos (i+1) := by
  rw [pos,width_succ]
  unfold middle length midpoint
  omega

theorem run_after (d : 0 < δ) (e : Relay.Performs p₁ c₀) (v : ∀ i, Recorded J (A₃ i))
    (l : ∀ i, j₃ i < (A₃ i).stops) (g : Device F) :
    Paid F (fun i => (A₃ i).batch ((A₃ i).middle (j₃ i)) (J.resume.run ((A₃ i).backArg p₁ g (j₃ i))).1)
      (fun i => (A₃ i).desk ((A₃ i).pos (j₃ i+1)))
      (fun i => (A₃ i).backCost δ (j₃ i)) :=
  (board_loop d (fun i => (v i).toSound) (fun i => in_back (l i))
    (fun i => back_segment (v i) e (l i) g)).congr (fun i => congrArg (A₃ i).desk (mid_next _ _))

end Track

end Timeline

end Uncut

end NR53.Phys
