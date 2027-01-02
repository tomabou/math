import NR15.Lith.Watch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Lith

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
variable {K : Matrix I I F}

open NR15.Height
variable {f : Ext F (I → F) →ₗ[F] F} {w' b' : ℤ} {y' : Ext F (I → F)}
variable {d : Ext F (I → F) →ₗ[F] F} {Q : FamilyOut F I}

theorem Damp.one (h : Damp f L p s B) (v : B 1 = 1) : f 1 = 0 :=
  h _ OnAxes.unit 0 0 1 le_rfl rfl (by rw [v];exact .nil)

theorem Damp.pair (m : Damp f L p s B) (h : Spin B) (u : Confined B L)
    (z : ∀ i, s i % 2 = 1) (l : i ∈ L) (r : j ∈ L)
    (w : p i + p j ≤ 0) {a b : I → F} (t : mat B a = axis F i) (q : mat B b = axis F j) :
    f (gen F a * gen F b) = 0 := by
  have e : OnAxes L (basisElt F i * basisElt F j) := by
    simpa using OnAxes.left l (OnAxes.left (F:=F) r OnAxes.unit)
  have k := u.inside.back (Set.Subset.refl _) e
  have v := m _ k (p i+p j) (s i+s j) (basisElt F i * basisElt F j)
    w (by have := z i;have := z j;omega)
    (by rw [LinearEquiv.apply_symm_apply];exact
      (Exposure.atom _ _ _).product (Exposure.atom _ _ _))
  have b₀ := m.one u.one
  have e₀ : vac (B 1) ≠ 0 := by rw [u.one,map_one];exact one_ne_zero
  have l₀ : B (gen F a * gen F b) = basisElt F i * basisElt F j + (form B).val a b • (1:D) := by
    rw [factor h e₀,u.one,mul_one,Form.two,Algebra.algebraMap_eq_smul_one,
      map_add,map_mul,push_gen,push_gen,t,q,map_smul,map_one]
  have n := congrArg B.symm l₀
  rw [LinearEquiv.symm_apply_apply,map_add,map_smul,show B.symm 1 = 1 from
    B.symm_apply_eq.mpr u.one.symm] at n
  rw [n,map_add,v,map_smul,b₀,smul_zero,add_zero]


end NR15.Lith
