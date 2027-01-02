import NR53.UncutComplete
import NR53.SkipClock

/-! The tape length counts the stops of exactly the same trajectory, through its first exhausted clock. -/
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

theorem visit_exact {z : Cabinet F} {j k : ℕ} (h : k ≤ j)
    (l : ∀ i < k, 0 < leftTime (hopBack^[i] z))
    (f : leftTime (hopBack^[k] z) = 0) :
    Skip.visits z j = k := by
  induction k generalizing z j with
  | zero =>
    change leftTime z = 0 at f
    cases j <;> simp [Skip.visits,f]
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      have m : 0 < leftTime z := l 0 (Nat.succ_pos _)
      rw [Skip.visits,ite_eq_right m.ne',show tick z = hopBack z from ite_eq_right m.ne']
      refine congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h) ?_ ?_)
      · intro i a
        rw [← Function.iterate_succ_apply]
        exact l _ (Nat.succ_lt_succ a)
      rw [← Function.iterate_succ_apply]
      exact f

def steps (z : Cabinet F) := Skip.visits z (leftTime z)

theorem steps_le (z : Cabinet F) : steps z ≤ leftTime z := Skip.visits_le _ _

theorem Full.measured {a : Track F} (v : Full J a) :
    steps a.start = a.stops :=
  visit_exact v.duration (Track.positive_steps v.script) v.finished

end Timeline

end Uncut

end NR53.Phys
