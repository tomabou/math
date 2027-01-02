import NR53.StableRankDebit
import NR53.SparseVisitPurse
import NR53.BendNoticeEntry

/-! Every nonzero temporary correction has an address in its own nonempty reservation list. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge

variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}

open EchoCheck Skew.Hubs.Delayed
variable {q : Reel F} {π : Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Classical
variable {ρ' : Fin n → ℕ} {A : Posted F (Fin n)} {l : ℕ}
variable {u v₀ : Delayed.Desk F w.peel.Tops (Fin n)}
  {Z₀ : Fin n → Finset w.peel.Free} {i₁ : Fin n} {b : ℕ}
variable {β : ℕ} {s₁ : Reserve.Station F} {Q : Reserve.Index} {j₁ : Fin n}

def targets (n : ℕ) (Q : Reserve.Index) :=
  univ.filter fun i : Fin n => 0 < Reserve.degree Q (i.val+1)

theorem degree_pos {j k : ℕ} (h : Reserve.nearby Q j k) : 0 < Reserve.degree Q j := by
  obtain ⟨i,r,_⟩ := h
  exact Nat.zero_lt_of_lt r

theorem targets_le (n : ℕ) (Q : Reserve.Index) :
    (targets n Q).card ≤ Reserve.volume Q (univ : Finset (Fin n)) := by
  rw [targets,card_filter]
  exact sum_le_sum fun i _ => by split <;> omega

end NR53.Front.Look
