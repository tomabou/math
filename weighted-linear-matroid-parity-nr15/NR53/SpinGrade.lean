import NR53.Spin
import NR53.ReadGrade

/-! Reversing one axis carries all components, including the entire equality component, with a uniform shift in both grades. -/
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

def switch (i : I) (p : I → ℤ) (j : I) := if j = i then -p j else p j

@[simp] theorem switch_twice (i : I) (p : I → ℤ) : switch i (switch i p) = p := by
  ext j
  by_cases e : j = i <;> simp [switch,e]

theorem lower (a : Exposure p s w b x y) (i : I) :
    Exposure p s (-p i + w) (-s i + b) (cut (coord F i) x) (cut (coord F i) y) := by
  exact a.cut_pair (priced_coord _ _ i)

theorem flip_same (i : I) (x : D) :
    flip F i (basisElt F i * x) = cut (coord F i) (flip F i x) := by
  rw [flip_apply,flip_apply,basisElt,← mul_assoc,gen_self,zero_mul,zero_add,
      map_add,CliffordAlgebra.contractLeft_contractLeft,add_zero]

theorem flip_other {i j : I} (e : i ≠ j) (x : D) :
    flip F i (basisElt F j * x) = -(basisElt F j * flip F i x) := by
  rw [flip_apply,flip_apply,basisElt,basisElt,cut_gen,
      show coord F i (axis F j) = 0 by simp [coord,axis,e],zero_smul,zero_sub,
      ← mul_assoc,gen_swap,neg_mul,mul_assoc,mul_add,neg_add]

theorem turn (a : Exposure p s w b x y) (i : I) :
    Exposure (switch i p) (switch i s) (w-p i) (b-s i) (flip F i x) (flip F i y) := by
  induction a with
  | nil =>
    simpa [switch] using Exposure.atom (F:=F) (switch i p) (switch i s) i
  | zero => rw [map_zero]; exact .zero
  | add _ _ h g => rw [map_add,map_add]; exact h.add g
  | scale r _ h => rw [map_smul,map_smul]; exact h.scale r
  | up _ k h => rw [map_zero]; exact h.up (by omega)
  | left j _ h =>
    by_cases e : i = j
    · subst j
      rw [flip_same,flip_same]
      exact (lower h i).change (by simp [switch]) (by simp [switch])
    · rw [flip_other e,flip_other e,← neg_one_smul F,← neg_one_smul F (_ * _)]
      exact ((h.left j).scale (-1)).change (by simp [switch,Ne.symm e]; omega)
        (by simp [switch,Ne.symm e]; omega)

end Spin

end NR53.Wedge
