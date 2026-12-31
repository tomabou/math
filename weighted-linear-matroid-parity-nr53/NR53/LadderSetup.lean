import NR53.LadderPublish
import NR53.ReserveAdmit

/-! Identify new candidates by the physical velocity of the old number. Extend the reservation index only for a new candidate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}
open Alarm Reserve
variable {π : Alarm.Plan} {d : Alarm.Record} {q q' : Reserve.Index}
  {τ β : ℕ} {z₀ z₁ : Office F}
variable {s₁ s₂ s₃ : Reserve.Station F}
open Stages Phys Phys.Bands Activity

def setup (x : Cabinet F) (n β : ℕ) : Reserve.Config F :=
  (contact x,x.1.1.1.1.1.2,n,β)

theorem setup_old (β : ℕ) (i : Fin n) :
    oldAt (setup x n β).1 i.val = true ↔ w.guide.active i := by
  rw [oldAt_iff];exact w.motion i

theorem setup_count (β : ℕ) (i : Fin n) :
    Reserve.amount (setup x n β) i.val =
      if w.guide.active i then 0 else Reserve.count x.1.1.1.1.1.2 n i.val := by
  simp only [Reserve.amount,w.setup_old];rfl

theorem admitted (i : Fin n) (β : ℕ) (h₀ : Reserve.Good q) :
    w.ReadyAt (allowEntry (setup x n β) q i.val) i := by
  unfold allowEntry
  split
  next h => exact .inl ((w.setup_old β i).mp h)
  exact w.ready_fan h₀ i

theorem registered_more (e : More q q' τ) (c₀ : Reserve.Good q)
    (d₀ : w.ReadyBook q A) : w.ReadyBook q' A :=
  fun _ v => w.ready_more e c₀ (d₀ _ v)

end Look
end NR53.Front
