import NR53.SwapRoot

/-! Original pairs and immediate children give different relations on the same axes. The first one tracks the side condition across reversal. -/
set_option autoImplicit false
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

namespace Structure

def together : Structure I → I → I → Prop
  | .void, _, _ => False
  | .pair i j, x, y => x ∈ ({i,j} : Set I) ∧ y ∈ ({i,j} : Set I)
  | .merge a b, x, y => a.together x y ∨ b.together x y
  | .stretchBy _ a, x, y => x ∈ a.zone ∧ y ∈ a.zone

def uniform : Structure I → (I → ℤ) → Prop
  | .void, _ => True
  | .pair j i, s => s j = s i
  | .merge a b, s => a.uniform s ∧ b.uniform s
  | .stretchBy _ a, s => a.uniform s

omit [Fintype I] [DecidableEq I] in
theorem member (m : α.together i j) : i ∈ α.zone ∧ j ∈ α.zone := by
  induction α with
  | void => exact False.elim m
  | pair | stretchBy => exact m
  | merge _ _ a b =>
    rcases (show _ ∨ _ from m) with u|v
    · exact ⟨.inl (a u).1,.inl (a u).2⟩
    · exact ⟨.inr (b v).1,.inr (b v).2⟩

omit [Fintype I] [DecidableEq I] in
theorem symm (m : α.together i j) : α.together j i := by
  induction α with
  | void => exact False.elim m
  | pair | stretchBy => exact And.symm m
  | merge _ _ a b => exact Or.imp a b m

omit [Fintype I] [DecidableEq I] in
theorem uniform.congr (m : α.uniform s) (v : ∀ i ∈ α.zone, s i = t i) : α.uniform t := by
  induction α with
  | void => trivial
  | pair i j =>
    exact (v i (by simp [zone])).symm.trans ((show s i = s j from m).trans
      (v j (by simp [zone])))
  | merge _ _ a b =>
    rw [uniform] at m ⊢
    exact ⟨a m.1 (fun i h => v i (.inl h)),b m.2 (fun i h => v i (.inr h))⟩
  | stretchBy _ _ a => exact a m v

omit [Fintype I] in
theorem uniform.change (m : α.uniform s) (v : α.Closed Z) : α.uniform (twist Z s) := by
  induction α with
  | void => trivial
  | pair i j =>
    rw [uniform] at m ⊢
    rw [Closed] at v
    simp [twist,m,v]
  | merge _ _ a b =>
    rw [uniform] at m ⊢
    rw [Closed] at v
    exact ⟨a m.1 v.1,b m.2 v.2⟩
  | stretchBy _ _ a => exact a m v

end Structure
end Spin

end NR53.Wedge
