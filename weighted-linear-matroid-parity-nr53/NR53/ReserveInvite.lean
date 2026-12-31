import NR53.ReserveGather

/-! Admit the positive-rate coordinates of a rank. Each admitted axis is considered once per side. -/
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

def selected (c : Config F) (b : Bool) (i : ℕ) :=
  (decide (rateAt c.1 i ≤ 1) && decide (1 ≤ rateAt c.1 i)) &&
  (if b then decide (i < c.2.1) else !(decide (i < c.2.1)))

def invite (c : Config F) (s : Sides) (d : Ids) : Sides :=
  (gather (selected c true) s.1 d,gather (selected c false) s.2 d)

theorem invite_at (c : Config F) (s : Sides) (d : Ids) (b : Bool) :
    sideAt (invite c s d) b = gather (selected c b) (sideAt s b) d := by
  cases b <;> rfl

theorem selected_iff (c : Config F) (b : Bool) (i : ℕ) :
    selected c b i = true ↔ rateAt c.1 i = 1 ∧ decide (i < c.2.1) = b := by
  cases b <;>
    simp only [selected,Bool.and_eq_true,decide_eq_true_eq,← le_antisymm_iff,
      ↓reduceIte,Bool.false_eq_true]
  simp

theorem invite_size (g : ∀ b, Exact (sideAt sₐ b)) (c : Config F) (d : Ids) :
    sideLen (invite c sₐ d) ≤ sideLen sₐ + 2*d.1 := by
  have h := (gather_spec (selected c true) (g true) d).2.1
  have k := (gather_spec (selected c false) (g false) d).2.1
  change (gather _ sₐ.1 d).1.1 + (gather _ sₐ.2 d).1.1 ≤ sₐ.1.1.1 + sₐ.2.1.1 + _
  exact (Nat.add_le_add h k).trans_eq (by simp [sideAt];ring)

end NR53.Reserve
