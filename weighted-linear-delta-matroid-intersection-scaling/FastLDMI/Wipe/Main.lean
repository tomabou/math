import FastLDMI.Wipe.Sweep

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Wipe
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Crossing Scant Peel
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}
open Thaw
variable (j₀ : Item V K) (xs : List (Item V K)) (v₁ : Axis V) (D₀ : Finset V)
  (l₀ h₀ : ℕ) (r₁ : List (Event V K))
variable (w₁ : Axis W) (A₁ : Matrix V W K) (C₀ : Finset V) (b₀ : Bool) (q₀ : V → ℤ)
  (A₂ : Matrix V V K) (T₀ : MM.Seed) (a₀ M₀ n₀ : ℕ)
variable [DecidableEq K]

theorem applyTo :
    Peel.applyTo T₀ v₁ w₁ M₀ n₀ b₀ D₀ l₀ h₀ (r₁.map erase) A₁ =
      Peel.applyTo T₀ v₁ w₁ M₀ n₀ b₀ D₀ l₀ h₀ r₁ A₁ := by
  unfold Peel.applyTo
  apply cross (f:=id) ⟨rfl,rfl⟩; intro t; dsimp only [id]
  apply cross (reverse erase r₁)
  intro y
  apply cross (index_all v₁ D₀ l₀ h₀ y)
  intro z
  rw [Wipe.transport]

theorem both :
    Peel.both T₀ v₁ M₀ n₀ b₀ D₀ l₀ h₀ (r₁.map erase) A₂ =
      Peel.both T₀ v₁ M₀ n₀ b₀ D₀ l₀ h₀ r₁ A₂ := by
  unfold Peel.both
  simp_rw [Wipe.applyTo]

theorem restore :
    Thaw.restore T₀ v₁ (r₁.map erase) A₂ = Thaw.restore T₀ v₁ r₁ A₂ := by
  unfold Thaw.restore
  apply cross (f:=id) ⟨rfl,rfl⟩; intro t; dsimp only [id]
  apply cross (reverse erase r₁)
  intro y
  apply cross (tags v₁ y)
  intro z
  rw [Wipe.descend]

theorem lower :
    Thaw.lower (r₁.map erase) A₂ = Thaw.lower r₁ A₂ := by
  induction r₁ generalizing A₂ with
  | nil => rfl
  | cons o r ih => exact ih (Thaw.undo o A₂)

end
end FastLDMI.Wipe
