import NR15.Tier.SwInput
import NR53.WideLabCompact
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}

variable {Z Z' : List (Fin n)} {init : Fin n → ℤ}

open Spin.Deferred
variable {h g : Fin n → F} {e : Ext F (Fin n → F)}
local notation "dt" => dotProductEquiv F (Fin n)

theorem axis_coord (i : Fin n) :
    dt (axis F i) = coord F i := by
  apply LinearMap.ext
  intro v
  exact axis_dot v i

theorem extra_arc :
    extra s d K = arc s (-(dt (lateRow s d K))) := by
  apply Contacts.physical_unique
  ext i j
  rw [extra_mat]
  change biv _ _ i j = (arc s (-(dt (lateRow s d K)))).val (axis F i) (axis F j)
  rw [arc_val,← axis_coord,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,LinearMap.neg_apply,LinearMap.neg_apply]
  simp only [dotProductEquiv_apply_apply,dot_axis,smul_eq_mul,biv,
    Matrix.sub_apply,Matrix.vecMulVec_apply]
  ring

def sample2 (c z : Fin n → F) : Ext F (Fin n → F) →ₗ[F] F :=
  vac.toLinearMap.comp ((cut (dt z)).comp (cut (dt c)))

theorem extra_test :
    tested (extra s d K) (axis F s) v e = sample2 (axis F s) v e := by
  rw [tested_eq,extra_arc,arc_action,axis_coord,map_add,
    cut_swap (coord F s) _,CliffordAlgebra.contractLeft_contractLeft,
    map_zero,neg_zero,add_zero,← axis_coord]
  rfl

end NR15.Radius
