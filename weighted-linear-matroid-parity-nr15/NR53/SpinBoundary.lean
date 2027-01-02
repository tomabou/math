import NR53.SpinNormal
import NR53.SpinRoot

/-! Changing the exposed pivot on a boundary. The row that reads the provisional pivot is independent of the selected nonzero term up to sign. -/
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

variable {X : List I} {A : Form F (I → F)} {g : (I → F) × Dual F (I → F)}

variable [Fintype I] {K N : Matrix I I F}

variable {j k : I} {f : Dual F (I → F)} 

variable {Y : List I} {M : (I → F) ≃ₗ[F] (I → F)}

inductive Boundary (j : I) : List I → I → Prop
  | keep : Boundary j [] j
  | move (k : I) : j ≠ k → Boundary j [j,k] k

omit [DecidableEq I] [Fintype I] in
theorem Boundary.nodup (h : Boundary j Y k) : Y.Nodup := by
  cases h with
  | keep => simp
  | move _ e => simp [e]

omit [Fintype I] in
theorem Boundary.price (h : Boundary j Y k) (p : I → ℤ) :
    twist Y p k = p j - weight p Y := by
  cases h with
  | keep => simp [twist]
  | move k e => simp [twist]

omit [Fintype I] in
theorem Boundary.stretch (h : Boundary j Y k) (p : I → ℤ) (l : ℤ) :
    twist Y (Wedge.stretch p j l) = Wedge.stretch (twist Y p) k l := by
  ext i
  cases h with
  | keep => simp [twist_nil]
  | move k e =>
    by_cases a : i = j
    · subst i; simp [twist,Wedge.stretch,e,Ne.symm e]; ring
    by_cases b : i = k
    · subst i; simp [twist,Wedge.stretch,e]; ring
    simp [twist,Wedge.stretch,a,b,Ne.symm a,Ne.symm b]

omit [Fintype I] in
theorem cross_read (e : j ≠ k) (x : D) :
    firstVec (flip F j (flip F k x)) k = -firstVec x j := by
  change vac (cut (coord F k) _) = -vac (cut (coord F j) x)
  rw [flip_apply,basisElt, map_add,cut_gen,map_add,map_sub,map_mul,vac_gen,zero_mul,
    sub_zero,show coord F k (axis F j) = 0 by simp [coord,axis,Ne.symm e],zero_smul,
    map_zero,zero_add,cut_swap,map_neg,flip_apply,map_add,
    CliffordAlgebra.contractLeft_contractLeft,add_zero,basisElt,cut_gen,
    show coord F k (axis F k) = 1 by simp [coord,axis],one_smul,map_sub,cut_gen,map_sub,
    map_sub,map_mul,vac_gen,zero_mul,sub_zero,show coord F j (axis F k) = 0 by
      simp [coord,axis,e],zero_smul,map_zero,sub_zero]

omit [Fintype I] in
theorem Boundary.read (h : Boundary j Y k) :
    ∃ c : F, c ≠ 0 ∧ ∀ x : D, firstVec (toggle F Y x) k = c * firstVec x j := by
  cases h with
  | keep => exact ⟨1,one_ne_zero,fun x => (one_mul _).symm⟩
  | move k e =>
    exact ⟨-1,neg_ne_zero.mpr one_ne_zero,fun x => (cross_read e x).trans (by simp)⟩

end Spin

end NR53.Wedge
