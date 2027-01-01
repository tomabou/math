import FastLDMI.Tier.RestorePrice.Start

/-! # Pulling a block of current test rows back to bottom coordinates -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.RestorePrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {R : Matrix V V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}

variable {s : ℕ} {α β : Jobs V K} {ρ : Move V}



def maskRows (g τ : V → V) (ρ : Move V) (i : V) (X : Matrix V V K) :=
  Matrix.of fun j k =>
    if ρ.down (τ j) ∧ label g τ ρ j = label g τ ρ i then X (τ j) k else 0

theorem mask_mul (g τ : V → V) (ρ : Move V) (i : V) (X B : Matrix V V K) :
    maskRows g τ ρ i X * B = maskRows g τ ρ i (X * B) := by
  ext j k
  by_cases t : ρ.down (τ j) ∧ label g τ ρ j = label g τ ρ i <;>
    simp [maskRows,t,Matrix.mul_apply]

theorem mask_need (n : maskRows g τ ρ i X h j ≠ 0) :
    ρ.down (τ h) ∧ label g τ ρ h = label g τ ρ i ∧ X (τ h) j ≠ 0 := by
  by_cases u : ρ.down (τ h) ∧ label g τ ρ h = label g τ ρ i
  · exact ⟨u.1,u.2,fun t => n (by rw [maskRows,of_apply,if_pos u,t])⟩
  exact (n (if_neg u)).elim

theorem mask_same (a : g h = g i) (u : g j = g i)
    (e : Trial.EqualOn (fun z => g z = g i) X F) : X h j = F h j := e h j a u

theorem right_same (e : Trial.EqualOn c X F) (z : Split c c A) :
    Trial.EqualOn c (X*A) (F*A) := by
  intro i j a b
  refine sum_congr rfl fun k _ => ?_
  dsimp only
  by_cases p : c k
  · rw [e _ _ a p]
  rw [z.right p b,mul_zero,mul_zero]

theorem restore_same (e : Trial.EqualOn (fun z => g z = g i) (X * A⁻¹) F)
    (v : Aligned g A) (u : IsUnit A.det) :
    Trial.EqualOn (fun z => g z = g i) X (F * A) := by
  have a := right_same e (v.split (Closed.level g i))
  rwa [Matrix.mul_assoc X,nonsing_inv_mul _ u,Matrix.mul_one] at a

theorem equal_seated (z : Clean σ g) (d : ρ.down (τ i)) (u : σ (ρ.other (τ i)) ≠ ρ.other (τ i))
    (h : label g τ ρ j = label g τ ρ i) :
    (ρ.down (τ j) = false → σ j ≠ j) := by
  intro a b
  rw [label,if_neg (by rw [a];decide),z.1 _ b,label,if_pos d] at h
  exact CleanAway z b u h

end
end FastLDMI.Tier.RestorePrice
