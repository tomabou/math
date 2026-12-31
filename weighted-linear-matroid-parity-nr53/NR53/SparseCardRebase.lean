import NR53.SparseCardDecode
import NR53.StretchAnchor

/-! A conceptual pocket may retain exact guide arrays for free in the invariant. Reifying it uses the latest scalar record and copies no matrix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
variable {i : Fin n} {y z : Fin n → F}
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)

open Alarm
variable {u : Alarm.Plan} {d : Alarm.Record}
open Pulse.Journal EchoCheck
open Skew.Hubs.EndTime Wedge.Ladder
variable {f : Reply F} {ρ : Fin n → ℕ} {N : ℕ} {j k : Fin n}
variable {b : Motion} {p : Mem ℕ} {s₀ : Pocket F} {t₀ : Mem F} {base : Mem ℕ}

def rebased (x : Cabinet F) (s : Pocket F) : Pocket F :=
  ((contact x).1.2.2.2,(contact x).2.2.2,s.2.2)

theorem denotes_rebased (x : Cabinet F) (h : x.1.1.1.1.1.1 = n) (s : Pocket F) :
    Denotes x n (rebased x s) := by
  subst n
  intro y
  rfl

include w

end Look

end NR53.Front
