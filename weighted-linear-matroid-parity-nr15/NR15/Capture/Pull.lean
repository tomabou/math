import NR15.Capture.Bridge
import NR53.SwapChoose
import NR53.RepairSupport
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Capture


open NR53 Matrix Finset Module Skew NR53.Branched
open NR53.Wedge NR53.Wedge.Spin
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p n m : ℕ}
  {A : Mat F r p} {J V K : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {D : Chart.Marks F}
  {u v : Ext F (Fin n → F) →ₗ[F] F}
  {x y : Ext F (Fin n → F)} {B : Wedge.Form F (Fin n → F)}
  {z w : Fin n → F} {i j : Fin n} {L : Set (Fin n)}
local notation "Vec" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {X : Matrix (Fin n) (Fin n) F} {G : Wedge.Form F (Fin n → F)}
  {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : (Fin n → F) →ₗ[F] (Fin n → F)} {q : Fin n → F × F}
  {v₀ : Branched.Addr} {l₀ : Ordinary.Answer} {w₀ : Chart.MixTable F}


def applyRows (X : Matrix (Fin n) (Fin n) F) := Xᵀ.mulVecLin

theorem rows_at (X : Matrix (Fin n) (Fin n) F) (i) :
    applyRows X (axis F i) = X i := by
  funext j
  change (Xᵀ j) ⬝ᵥ axis F i = Xᵀ j i
  exact dot_axis _ _

theorem form_change (X : Matrix (Fin n) (Fin n) F) (G : Wedge.Form F (Fin n → F)) (i j : Fin n) :
    (G.pull (applyRows X)).val (axis F i) (axis F j) = Repair.transport X (physical G) i j := by
  change G.val (applyRows X (axis F i)) (applyRows X (axis F j)) = _
  rw [rows_at,rows_at,Repair.transport,mul_apply]
  conv => lhs;rw [← sum_vec (X j)]
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  rw [map_smul,smul_eq_mul,mul_comm,transpose_apply,mul_apply]
  congr 1
  conv => lhs;rw [← sum_vec (X i)]
  rw [map_sum,LinearMap.sum_apply]
  apply sum_congr rfl
  intro h _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rfl

theorem pulled (h : physical G = Repair.transport X (physical B)) (x : W) :
    scalarRow B (push (applyRows X) x) = scalarRow G x := by
  change vac (B.C _) = vac (G.C _)
  rw [B.natural,vac_push]
  apply congrArg vac
  apply (Spin.entire x).form_eq
  intro i _ j _
  rw [form_change,← h]
  rfl


end NR15.Capture
