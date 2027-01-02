import NR15.Bridge.Price
import NR15.Tier.SvChange
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bridge

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}

open NR15.Height
variable {J : Type} [DecidableEq J] [Fintype J]
  {H₀ : Form F (J → F)} {p₀ s₀ : J → ℤ}
  {f : (I → F) →ₗ[F] (J → F)} {Z₀ : List J}
  {B₀ : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}

theorem through {K : Type} (f : (I → F) →ₗ[F] (J → F))
    (g : (J → F) →ₗ[F] (K → F)) (x : D) :
    Wedge.push (g.comp f) x = Wedge.push g (Wedge.push f x) := by
  induction x using Wedge.induction with
  | scalar => rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  | add _ _ h g => rw [map_add,map_add,map_add,h,g]
  | left _ _ h => rw [map_mul,map_mul,map_mul,push_gen,push_gen,push_gen,h]; rfl

theorem stable (a : Spin B₀) (t : B₀ 1 = 1) (x : Ext F (J → F)) :
    H₀.C (B₀ x) = Wedge.push (mat B₀) ((forestForm H₀ B₀).C x) := by
  have u := factor (a.chain (paired H₀)) (vac_ne (Radius.root_one t H₀)) x
  rw [Radius.root_one t,mul_one,Radius.root_mat a t] at u
  exact u

theorem apply_read (a : Spin B₀) (t : B₀ 1 = 1) (b : Spin B) (g : B 1 = 1)
    (u : (I → F) →ₗ[F] (J → F))
    (d : f.comp (mat B) = (mat B₀).comp u)
    (k : forestForm H B = (forestForm H₀ B₀).pull u) (x : D) :
    read H₀ H f Z₀ (B x) = observe H₀ Z₀ (B₀ (Wedge.push u x)) := by
  have e : Wedge.push f (H.C (B x)) = H₀.C (B₀ (Wedge.push u x)) := by
    rw [stable b g,stable a t,k,Form.natural,← through,← through,d]
  change observe H₀ Z₀ ((pairing H₀).symm (Wedge.push f (H.C (B x)))) = _
  rw [e,← pairing_apply,LinearEquiv.symm_apply_apply]


end NR15.Bridge
