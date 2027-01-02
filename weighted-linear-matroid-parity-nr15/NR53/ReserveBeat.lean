import NR53.ReserveSignalCost
import NR53.ReserveNextPin
import NR53.ReserveTakeCost

/-! A single controller step gives absolute priority to the posting queue. A positive budget is attached to the very same branch and queue transition as the state change. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}
variable {d₁ d₂ d₃ : Ids} {N O : Table F H (Fin n)} {D₀ : Fin n → Prop}
variable {X₀ : Data F} {G : Posted F (Fin n)} {A₀ A₁ : Set (Fin n)}
  {Y₀ Y₁ : Mem Bool}
variable {B₀ : Bins} {a₀ a₁ a₂ : Agenda}
variable {c₀ : Reserve.Config F} {s₁ s₂ : Station F} {r₀ : ℕ}
variable {w₀ w₁ w₂ : Queue F} {p₀ : Policy F}
variable {r : Mem ℕ} {x₁ x₂ x₃ : Pin} {u₀ u₁ u₂ : Inbox} {e₀ : Reserve.Event}
  {f₁ : ℕ → Reserve.Event} {E₁ E₂ : Reserve.Event → Prop}
variable {s₀ s₁' s₂' : Shelf} {f₂ : ℕ → Bool} {t₂ : Bool}
variable {sₐ s_b : Sides} {cₐ c_b : Bool}

section

abbrev Foyer (F : Type) := Queue F × Inbox × Sides

def wakeFront (p : Policy F) (y : Foyer F) : Foyer F :=
  (ringAt y.1 p.1.2.2.2 y.2.1,later y.2.1,y.2.2)

def signalAfter (p : Policy F) (r : Mem ℕ) (y : Foyer F) (w : Queue F) :=
  if permit y.1 p then signals w p r (target y.1) y.2.1 y.2.2 else y.2

def extraSide (p : Policy F) (y : Foyer F) :=
  if permit y.1 p then sideWork p.1 y.2.2 (target y.1) else 0

def busy (y : Foyer F) := !(decide (y.1.2.1.1 = 0) && decide (y.2.1.1.1 = 0))

def Beat (p : Policy F) (r : Mem ℕ) (y y' : Foyer F) (t : ℕ) :=
  if y.1.2.1.1 = 0 then
    0 < y.2.1.1.1 ∧ y' = wakeFront p y ∧ t = p.1.2.2.2+1
  else
    ∃ k, Choose p y.1 y'.1 k ∧ y'.2 = signalAfter p r y y'.1 ∧ t = k + extraSide p y

theorem Choose.degree_cost (c : Choose p₀ w₀ w₁ t) (a : permit w₀ p₀ = true) :
    degree w₁.1.2 (target w₀ + 1)*(p₀.1.2.2.2+1) ≤ t := by
  obtain ⟨l,_,_,q⟩ := c.accept a
  exact le_trans (Nat.mul_le_mul_right _ ((Nat.le_add_right _ l).trans
    (Nat.le_add_right _ 2))) ((Nat.le_add_left ..).trans q)

variable {y₀ y₁ : Foyer F}
theorem Beat.positive (b : Beat p₀ r y₀ y₁ t) : 1 ≤ t := by
  unfold Beat at b
  split at b
  · rw [b.2.2];exact Nat.succ_pos _
  obtain ⟨_,d,_,rfl⟩ := b
  exact d.positive.trans (Nat.le_add_right ..)

theorem Beat.busy (b : Beat p₀ r y₀ y₁ t) : Reserve.busy y₀ = true := by
  unfold Beat at b
  simp [Reserve.busy]
  split at b <;> omega

end

/-! The two agendas are processed until both are empty. This trace records every controller decision and its charge. -/
section
variable {y₀ y₁ y₂ : Foyer F}

inductive Pace (p : Policy F) (r : Mem ℕ) : Foyer F → Foyer F → ℕ → ℕ → Prop where
  | stop {z : Foyer F} : busy z = false → Pace p r z z 0 0
  | take {z y u : Foyer F} {l k t : ℕ} : Beat p r z y t →
      Pace p r y u l k → Pace p r z u (l+1) (t+k)

namespace Pace
variable (run₀ : Pace p₀ r y₀ y₁ l t)
include run₀

theorem length_le : l ≤ t := by
  induction run₀ with
  | stop => exact le_rfl
  | take h _ ih => rw [Nat.add_comm _ 1];exact Nat.add_le_add h.positive ih

theorem empty : busy y₁ = false := by
  induction run₀ with
  | stop h => exact h
  | take _ _ ih => exact ih

theorem start (e : busy y₀ = false) : y₁ = y₀ := by
  cases run₀ with
  | stop => rfl
  | take h => exact absurd h.busy (by simp [e])

theorem next (e : busy y₀ = true) :
    ∃ w k h, Beat p₀ r y₀ w h ∧ Pace p₀ r w y₁ (l-1) k ∧ t = h+k ∧ 0 < l := by
  cases run₀ with
  | stop h => exact absurd e (by simp [h])
  | take h u => exact ⟨_,_,_,h,u,rfl,Nat.succ_pos _⟩

end Pace

end

end NR53.Reserve
