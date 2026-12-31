import NR53.SpinLine
import NR53.SpinBoundary

/-! P.15.2. The complete one-axis image at the provisional pivot and the single bordered kernel computation agree up to a nonzero scalar. -/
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

def assembled (A : Form F (I → F)) (M : (I → F) ≃ₗ[F] (I → F)) :=
  (pairing A).trans (change M)

def outCol (B : Op) (k : I) (i : I) := mat B (axis F i) k
def oldCol (M : (I → F) ≃ₗ[F] (I → F)) (j : I) := (coord F j).comp M.toLinearMap

theorem col_ne (h : Spin B) (e : vac (B 1) ≠ 0) (k : I) : outCol B k ≠ 0 := by
  obtain ⟨x,a⟩ := (mat_bij h e).2 (axis F k)
  intro d
  have b : (coord F k).comp (mat B) = 0 := coordinates (fun i => congrFun d i)
  have m := LinearMap.congr_fun b x
  rw [LinearMap.comp_apply,a] at m
  simp [coord,axis] at m

omit [Fintype I] in
theorem raw_eq (j : I) (i : I) :
    firstVec (assembled A M ((toggle F X).symm (basisElt F i))) j =
    signal A X (oldCol M j) i := by
  rw [assembled,LinearEquiv.trans_apply,change_apply,first_push,signal,oldCol,rootFlip,
      LinearEquiv.trans_apply,← eval_first]
  rfl

omit [Fintype I] in
theorem comparison (b : Boundary j Y k)
    (e : vac (pivot (assembled A M) X Y 1) ≠ 0) :
    let G := pivot (assembled A M) X Y
    ∃ t : F, t ≠ 0 ∧ outCol G k = t • signal A X (oldCol M j) := by
  let G := pivot (assembled A M) X Y
  obtain ⟨c,z,r⟩ := b.read (F:=F)
  refine ⟨(vac (G 1))⁻¹*c,mul_ne_zero (inv_ne_zero e) z,?_⟩
  ext i
  change (vac (G 1))⁻¹ * firstVec (toggle F Y (assembled A M
    ((toggle F X).symm (basisElt F i)))) k = (_ * c) * signal _ _ _ _
  rw [r,raw_eq,mul_assoc]

theorem pivot_column (h : X.Nodup) (b : Boundary j Y k)
    (e : vac (pivot (assembled A M) X Y 1) ≠ 0) :
    let d := oldCol M j
    let G := pivot (assembled A M) X Y
    KernelLine (oddMatrix A X d) (oddVector A X d) ∧
      ∀ z, oddMatrix A X d *ᵥ z = 0 → z ≠ 0 →
         ∃ a : F, a ≠ 0 ∧ raised A X d z = a • outCol G k := by
  let G := pivot (assembled A M) X Y
  obtain ⟨c,nc,s⟩ := comparison b e
  have v : signal A X (oldCol M j) ≠ 0 := by
    intro u
    exact col_ne (B:=G) (pivot_spin ((paired _).chain (changed _)) _ _) e k
      (s.trans (by rw [u,smul_zero]))
  refine ⟨(line h v).1,fun z a w => ?_⟩
  obtain ⟨t,nt,r⟩ := (line h v).2 z a w
  exact ⟨t/c,div_ne_zero nt nc,by rw [s,smul_smul,div_mul_cancel₀ _ nc,r]⟩

end Spin

end NR53.Wedge
