import NR53.CableLine
import NR53.CableView

/-! Independently solving the same bordered kernel on a compressed forest gives a proportional truncated input, even when the unbordered corner is singular. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}

open scoped Classical
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}

variable [DecidableEq F] {σ : Session F I} {κ : Archive F I}

theorem Archive.LineAt.compare {μ : Archive F I} {τ : Session F I}
    (c : κ.LineAt Δ K o) (old : κ.Feed Δ π K σ) (alt : μ.Feed Δ π K τ)
    (u : o < κ.count) (b : o' < μ.count)
    (same : ∀ i, μ.zone o' i ↔ κ.zone o i)
    (eq : ∀ i, μ.past o' i = κ.past o i) :
    Proportional (τ.input o') (σ.input o) := by
  obtain ⟨Z,f,y,n,m,h,d⟩ := c
  obtain ⟨v,t,p,g⟩ := old.image o u Z n m f h y d.kill d.ne
  have a : Exactly Δ {i | μ.zone o' i} Z :=
    fun i => (m i).trans (and_congr_left' (same i).symm)
  obtain ⟨w,t',p',g'⟩ := alt.image o' b Z n a f (fun i => (eq i).trans (h i)) y d.kill d.ne
  obtain ⟨r,h₀⟩ := d.gen v t
  obtain ⟨s,h₁⟩ := d.gen w t'
  have q : r ≠ 0 := by intro z;exact p (by rw [h₀,z,zero_smul])
  have l : s ≠ 0 := by intro z;exact p' (by rw [h₁,z,zero_smul])
  refine ⟨s/r,div_ne_zero l q,fun i => ?_⟩
  simp only [g,g',same,h₀,h₁,raised_smul,Pi.smul_apply,smul_eq_mul]
  split
  · rw [← mul_assoc,div_mul_cancel₀ _ q]
  · rw [mul_zero]
end Spin

end NR53.Wedge
