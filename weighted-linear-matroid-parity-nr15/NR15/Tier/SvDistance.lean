import NR15.Tier.SvBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Wedge NR53.Wedge.Spin Matrix Skew Finset Module Classical
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "P" => (I → F) × Dual F (I → F)
local notation "Endo" => Module.End F ((I → F) × Dual F (I → F))
variable {x y : Ext F (I → F)} {u v : (I → F)} {p q r : (I → F) × Dual F (I → F)} {a b c : I} {h : (I → F) →ₗ[F] F}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {M N : Module.End F ((I → F) × Dual F (I → F))} {s t w : I → ℤ} {l d : ℤ} {A : Form F (I → F)}
  {L J : Set I}

variable {i j k : Dir I} {f : Ext F (I → F) →ₗ[F] F}
variable {S T : Set (Ext F (I → F))}
variable {M' N' : Module.End F ((I → F) × Dual F (I → F))} {e : ℤ}

variable {P₀ P₁ : FamilyOut F I} {α β : Spin.Structure I} {π : I → ℤ} {r₀ : Bool}

variable {Y : Set I} {g : Spin B} {g' : Spin E}

variable {W G : Matrix I I F} {C : Form F (I → F)} {R : (I → F) ≃ₗ[F] (I → F)}

theorem distance (h : Built r₀ α π s t P₀ B) (p : Paired Y α)
    (old : α.zone = Set.univ) (q : Legal s t A)
    {s' t' π' : I → ℤ} {r' : Bool}
    (u : Built r' β π' s' t' P₁ E) (m : Closed Y β)
    (fresh : β.zone = Set.univ) (w : Legal s' t' C)
    (z : forestForm A B = forestForm C E)
    (k : Window s s' W d) (v : ∀ x, Wᵀ *ᵥ mat E x = mat B x) (b : 0 ≤ d) :
    radius Y α ≤ 2*d := by
  obtain ⟨g,_,_,_,h₀⟩ := build h p
  obtain ⟨f,_,_,_,u₀⟩ := build u m.paired
  have r := u₀.complete fresh w
  rw [m.zero] at r
  exact h₀.limit old q (by omega)
    (k.compare (g:=g) (g':=f) h.confined.one u.confined.one z v r)

end NR15.Radius
