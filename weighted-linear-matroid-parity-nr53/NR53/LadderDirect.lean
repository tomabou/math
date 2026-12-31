import NR53.LadderRun
import NR53.ReserveDirect

/-! Coverage of the direct queries uses the reservation invariant and the bipartite side bound for a temporary list. No search for a new child scans an entire vector for unit cost. -/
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
variable {cmd : Reserve.Action} {b' r₀ : ℕ}
variable {d₁ d₂ d₃ : Ids} {β' : ℕ}
variable {zₐ z_b z_c : Reserve.Queue F} {pₐ : Reserve.Policy F}
  {B₀ : Bins} {Y₀ : Mem Bool} {t₀ : ℕ}
variable {rₐ : Mem ℕ} {lₐ : Fin n}
variable {uₐ u_b : Inbox} {r_b : Mem ℕ}
variable {sₐ s_b : Sides} {cₐ c_b : Bool} {L' : Set (Fin n)}
variable {yₐ y_b y_c : Foyer F} {r' t' a' k' l' : ℕ}
variable {Y₁ Y₂ : Mem Bool} {r_c r_d : Mem ℕ}

theorem indirect_iff (i : Fin n) :
    indirect (setup x n β) Y₁ i.val = true ↔ w.guide.velocity i = 1 ∧ Y₁ i.val ≠ true := by
  have u := w.guide.possible i
  have r : rateAt (setup x n β).1 i.val = w.guide.velocity i := w.view.speed i
  simp only [indirect,r,Bool.and_eq_true,decide_eq_true_eq]
  cases y : Y₁ i.val <;> simp
  omega

theorem directs (s : Output π x d) (h : w.Buffer d β u zₐ.1 b) (Y₁ : Mem Bool) :
    Accessible w.afterData zₐ (setup x n β) Y₁ u := by
  intro i l
  rw [ne_eq,w.indirect_iff] at l
  unfold localQueue
  split
  next p =>
    have m := fan_more x.1.1.1.1.1.2 n i.val zₐ.1.2
    have z := h.lists.good ((seed_more ..).good good_base)
    exact w.registered_raw s (h.lists.trans m) h.reached
      (w.registered_more m z h.ready) (w.ready_fan z i)
  next p =>
    have r := w.guide.possible i
    have f : w.guide.velocity i ≠ 1 := fun e => l ⟨e,p⟩
    exact w.stationary s h (by omega)

theorem at_direct (s : Output π x d) (h : w.Buffer d β u zₐ.1 b)
    (a : Reserve.Allows L Y₀) (r : Mem ℕ) (Y₁ : Mem Bool) (d₁ : Ids) :
    Direct w.afterHubs L w.fixedOld u r d₁ (directPass zₐ (policy n x β Y₀) r Y₁ d₁)
      (indirect (setup x n β) Y₁) :=
  direct_info (w₀:=zₐ) h.state (w.admission a) (w.directs (zₐ:=zₐ) s h Y₁) r d₁

end Look
end NR53.Front
