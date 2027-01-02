import NR53.SpinPrice
import NR53.UndoPrice

/-! The half-open pivot column P.14.10 and the exact residual transformation. -/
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

variable [DecidableEq I] {p s : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}

variable {q t u d : I → ℤ} {X Y : List I}

variable [Fintype I] {M L : (I → F) ≃ₗ[F] (I → F)}

variable {a k : I} {v : I → F} {l : ℤ}

def shear (a : I) (v : I → F) (m : v a = 1) : (I → F) ≃ₗ[F] (I → F) :=
  LinearEquiv.ofBijective (rebase a v) (by
    have q : Function.Injective (rebase a v) := by
      intro x y e
      have t : rebase a v (x-y) = 0 := by rw [map_sub,e,sub_self]
      have g : v ⬝ᵥ (x-y) = 0 := by rw [← rebase_same a,t]; rfl
      have r : x-y = (x-y) a • axis F a := by
        rw [rebase,LinearMap.coe_mk,AddHom.coe_mk,g,zero_sub,neg_smul,← sub_eq_add_neg,
            sub_eq_zero] at t
        exact t
      have b := congrArg (fun u => v ⬝ᵥ u) r
      simp only [dotProduct_smul,dot_axis,m,smul_eq_mul,mul_one,g] at b
      exact sub_eq_zero.mp (r.trans (by rw [← b,zero_smul]))
    exact ⟨q,LinearMap.injective_iff_surjective.mp q⟩)

theorem shear_apply (m : v a = 1) (x : I → F) : shear a v m x = rebase a v x := rfl

theorem shear_symm (m : v a = 1) (i : I) :
    (shear a v m).symm (axis F i) = axis F i - offset a v i • axis F a := by
  have r : rebase a v (axis F a) = axis F a := by
    rw [rebase_axis]; simp [offset,m,axis]
  apply (shear a v m).injective
  rw [LinearEquiv.apply_symm_apply,shear_apply,map_sub,map_smul,r,rebase_axis,add_sub_cancel_right]

structure PivotAt (M : (I → F) ≃ₗ[F] (I → F)) (p s q t : I → ℤ) (a k : I) (l : ℤ) : Prop where
  flag : Flag M p s q t
  price : p a = q k
  coeff : M (axis F a) k ≠ 0
  pos : 0 < l

namespace PivotAt
variable (r : PivotAt M p s q t a k l)

def rho (M : (I → F) ≃ₗ[F] (I → F)) (p : I → ℤ) (a k : I) (l : ℤ) (i : I) :=
  if 0 ≤ p i - p a ∧ p i - p a < 2*l then M (axis F i) k / M (axis F a) k else 0

omit [Fintype I] in
include r in
theorem self : rho M p a k l a = 1 := by
  rw [rho,ite_eq_left (by have := r.pos; omega),div_self r.coeff]

omit [Fintype I] in
include r in
theorem side : t k = s a := (r.flag a k r.coeff).2

omit [Fintype I] in
include r in
theorem allowed : Allowed p s a (rho M p a k l) := by
  intro i h
  rw [rho] at h
  split at h
  · obtain ⟨u,v⟩ := r.flag i k (fun z => h (by rw [z,zero_div]))
    exact ⟨r.price.trans_le u,r.side.symm.trans v⟩
  · exact (h rfl).elim

def pivotMap := shear a (rho M p a k l) r.self
def tail := r.pivotMap.symm.trans M

theorem tail_coeff (i j : I) :
    r.tail (axis F i) j = M (axis F i) j - offset a (rho M p a k l) i * M (axis F a) j := by
  rw [tail,pivotMap,LinearEquiv.trans_apply,shear_symm,map_sub,map_smul,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul]

theorem tail_pivot : r.tail (axis F a) = M (axis F a) := by
  ext j; rw [r.tail_coeff,offset,r.self]; simp [axis]

end PivotAt

end Spin

end NR53.Wedge
