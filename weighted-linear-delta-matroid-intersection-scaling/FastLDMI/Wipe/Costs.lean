import FastLDMI.Wipe.Main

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

theorem ofFn_cost (w : Unroll.Path P U s) (e : Bounded s (R*M)) (a : Short s)
    (o : ∃ c, Width s D c ∧ (∑ i,c i) ≤ p) (u : k ≤ v.len) :
    Costs v M R p D (List.ofFn s) := by
  suffices ∀ (r : List (Event V K)), List.ofFn s = r → Costs v M R p D r from
    this _ rfl
  intro r z
  have y : k = r.length := by rw [← z,List.length_ofFn]
  subst k
  have g : s = r.get := List.ofFn_injective (by rw [List.ofFn_get]; exact z)
  subst s
  exact ⟨u,⟨P,U,⟨w⟩⟩,e,a,o⟩

theorem unclip (φ : Finset V → Bool) :
    Veil.forward φ (r₁.map erase) = Veil.forward φ r₁ := by
  rw [Veil.forward,Veil.forward,← List.map_reverse,List.map_map];rfl

theorem transform (φ : Finset V → Bool) :
    Shear.transport b₀ φ (r₁.map erase) = Shear.transport b₀ φ r₁ := by
  unfold Shear.transport;rw [unclip]

def fee (M n β R p : ℕ) := limit M β R p + 1 + (4 + n*(4+n*11+4) + 1 +
        (limit M β R p + 1 + (4 + n*(4+n*11+4) + 1 + 1)))

theorem run (F : Setup T K v v M β R) (w : Unroll.Path P U s) (e : Bounded s (R*M))
    (a : Short s) (o : ∃ c, Width s D c ∧ (∑ i,c i) ≤ p) (u : k ≤ v.len) :
    let r := (List.ofFn s).map erase
    let H := Shear.transport b₀ (omitFlag D l₀ h₀) r
    (Peel.both T v M (M^2) b₀ D l₀ h₀ r A₂).Ensures (fun B => B = Hᵀ * A₂ * H)
      (fee M v.len β R p) := by
  dsimp only
  rw [both,transform]
  exact both_val F (ofFn_cost w e a o u) b₀ l₀ h₀ _

end
end FastLDMI.Wipe
