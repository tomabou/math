import NR15.Tier.YzEcho
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Track
open NR53 NR53.Wedge NR53.Wedge.Spin
variable {F I : Type} [Field F] [DecidableEq I] [Fintype I]

/-- Only slots strictly inside a thawed cut contribute to thin-cell signals. -/
def Resonant (gate : Set I → Prop) (Δ : Set I) (chk : Check F I) : Check F I :=
  fun t L π p s l j v B => chk t L π p s l j v B ∧
    (gate L → Echo Δ L π (stretch p j l) 0 B)

end NR15.Tier.Track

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
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {Δ : Set I}
open scoped Classical
variable {σ : Session F I}

open NR15.Tier.Track

theorem Taped.limitCheck {a b : Check F I} (t : Taped a r o α π p s P₀ A₀)
    (z : ∀ o L π p s l j v G, L ⊆ α.zone → a o L π p s l j v G → b o L π p s l j v G) :
    Taped b r o α π p s P₀ A₀ := by
  induction t with
  | void => exact .void
  | pair n v y => exact .pair n v y
  | merge _ _ d i j =>
    exact .merge (i (fun _ _ _ _ _ _ _ _ _ k => z _ _ _ _ _ _ _ _ _ (k.trans Set.subset_union_left)))
      (j (fun _ _ _ _ _ _ _ _ _ k => z _ _ _ _ _ _ _ _ _ (k.trans Set.subset_union_right))) d
  | raise _ a b c d f g h i k u => exact .raise (u z) a b c d f g h i (z _ _ _ _ _ _ _ _ _ (Set.Subset.refl _) k)
  | adjust _ a b c => exact .adjust (c z) a b

end Spin
end NR53.Wedge
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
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
namespace Upper
variable {c d₀ : Upper I} {ρ ρ' φ φ' : I → I}
variable {W : List I} {H K : Form F (I → F)} {Δ : Set I}
variable {J₀ J₁ C : Form F (I → F)} {R₀ R₁ : FamilyOut F I}
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {σ : Session F I}
open scoped Classical

open NR15.Tier.Track

theorem Taped.limitCheck {a b : Check F I} (t : Taped a r o c ρ π p s P₀ A₀)
    (z : ∀ o L π p s l j v G, L ⊆ c.zone → a o L π p s l j v G → b o L π p s l j v G) :
    Taped b r o c ρ π p s P₀ A₀ := by
  induction t with
  | real h => exact .real (h.limitCheck z)
  | cut d e f g h => exact .cut d e f g h
  | merge _ _ d i j =>
    exact .merge (i (fun _ _ _ _ _ _ _ _ _ k => z _ _ _ _ _ _ _ _ _ (k.trans Set.subset_union_left)))
      (j (fun _ _ _ _ _ _ _ _ _ k => z _ _ _ _ _ _ _ _ _ (k.trans Set.subset_union_right))) d
  | raise _ a b c d f g h i k u => exact .raise (u z) a b c d f g h i (z _ _ _ _ _ _ _ _ _ (Set.Subset.refl _) k)
  | adjust _ a b c => exact .adjust (c z) a b


end Upper
end NR53.Wedge.Spin.Deferred

