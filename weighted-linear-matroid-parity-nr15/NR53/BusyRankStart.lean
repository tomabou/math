import NR53.BusyDeskPost
import NR53.QuietSpanHistory

/-! A closed part not yet live cannot be bypassed by any legal first operation at its new rank. A different part has no work. -/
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
open Matrix Wedge.Ladder
variable {L : Set (Fin n)} {V : w.afterHubs.Resolution} {N : ℕ}
  {f : Cursor F} {Y : Mem Bool}
open Skew.Hubs.EndTime
variable {old pins names : Mem ℕ} {k₁ : Fin n}
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {i₂ : Fin n} {v₁ v₂ : Delayed.Desk F w.peel.Tops (Fin n)}
  {k₂ r₂ t₂ : ℕ}

theorem dead_quiet (f : Function.Injective ρ) (c : ¬w.opening (w.parts.ofAxis i₁))
    (t : u.Done w.afterHubs (w.eligible ρ Z₀ (ρ i₁)))
    (a : ¬(u.M (w.afterHubs.ofAxis i₁)).live) :
    w.quietPosts (w.eligible ρ Z₀ (ρ i₁+1)) u := by
  intro j e p
  exact t.1 j (w.scope_local f c e (fun q => a (by rw [← q];exact p.1))) p

theorem only_wake (f : Function.Injective ρ) (c : ¬w.opening (w.parts.ofAxis i₁))
    (t : u.Done w.afterHubs (w.eligible ρ Z₀ (ρ i₁)))
    (a : ¬(u.M (w.afterHubs.ofAxis i₁)).live) (z : ¬Heard w.afterData u.L u.order i₁)
    (m : Delayed.Move w.afterHubs (w.eligible ρ Z₀ (ρ i₁+1)) w.fixedOld u v₀) :
    ∃ j t y, w.parts.ofAxis j = w.parts.ofAxis i₁ ∧ ¬w.guide.active j ∧
      Delayed.First w.afterData u.L u.order j t y ∧ v₀ = u.wakeAt w.afterHubs j t y := by
  have q := w.dead_quiet f c t a
  cases m with
  | wake h _ d l =>
    have g := w.new_scope_rank f h (fun r => t.2 _ r d ⟨_,_,l.issued,l.hit⟩)
    refine ⟨_,_,_,g.1,?_,l,rfl⟩
    intro b
    obtain rfl := g.2 b
    exact z ⟨_,_,l.issued,l.hit⟩
  | rise h p e _ _ _ => exact (e (q _ h p)).elim
  | issue h p e _ _ => exact (e (q _ h p)).elim

end NR53.Front.Look
