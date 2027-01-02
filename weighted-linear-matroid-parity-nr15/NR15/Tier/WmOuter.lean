import NR15.Tier.WaShared
import NR53.TieLabLocalPairing
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}



open Gauge Retie

def forwardEquiv (h : IsUnit G) : (Fin n → F) ≃ₗ[F] (Fin n → F) where
  toLinearMap := Matrix.toLin' Gᵀ
  invFun := (G⁻¹)ᵀ.mulVec
  left_inv x := by
    change (G⁻¹)ᵀ *ᵥ Gᵀ *ᵥ x = x
    rw [mulVec_mulVec,← transpose_mul,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h),
      transpose_one,one_mulVec]
  right_inv x := by
    change Gᵀ *ᵥ (G⁻¹)ᵀ *ᵥ x = x
    rw [mulVec_mulVec,← transpose_mul,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h),
      transpose_one,one_mulVec]

theorem swap_one (h : IsUnit G) :
    Wedge.Spin.change (forwardEquiv h) 1 = 1 := by rw [change_apply,map_one]

theorem swap_mat (h : IsUnit G) : mat (Wedge.Spin.change (forwardEquiv h)) = Matrix.toLin' Gᵀ := by
  apply LinearMap.ext
  intro x
  change (vac (Wedge.Spin.change (forwardEquiv h) 1))⁻¹ • firstVec (Wedge.Spin.change (forwardEquiv h) (gen F x)) = _
  rw [swap_one,map_one,inv_one,one_smul,change_apply,push_gen]
  rw [first_atom]
  rfl

theorem swap_map (h : IsUnit G) (A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) :
    mat ((Wedge.Spin.change (forwardEquiv h)).trans A) = relabel (mat A) G := by
  rw [unit_mat (changed _) (swap_one h),swap_mat]
  rfl

variable [NeZero n]
theorem swap_phys (h : IsUnit G) (w : A₀ 1 = 1) :
    physical (form ((Wedge.Spin.change (forwardEquiv h)).trans A₀)) = Repair.transport G (physical (form A₀)) := by
  rw [unit_form (changed _) (swap_one h) w,Forest.physical_sum,swap_mat,Forest.physical_pull]
  have z : physical (form (Wedge.Spin.change (forwardEquiv h))) = 0 := by
    ext i j
    change (form (Wedge.Spin.change (forwardEquiv h))).val (axis F i) (axis F j) = 0
    rw [form_apply,change_apply,vac_push,map_mul,vac_gen,zero_mul,zero_div]
  rw [z,zero_add]
  simp [dual]

set_option maxHeartbeats 750000 in
theorem swap_form (h : IsUnit G) (w : A₀ 1 = 1) :
    physical (forestForm H₀ ((Wedge.Spin.change (forwardEquiv h)).trans A₀)) =
      Repair.transport G (physical (forestForm H₀ A₀)) := by
  unfold forestForm
  rw [show ((Wedge.Spin.change (forwardEquiv h)).trans A₀).trans (pairing H₀) =
    (Wedge.Spin.change (forwardEquiv h)).trans (A₀.trans (pairing H₀)) from LinearEquiv.ext (fun _ => rfl)]
  exact swap_phys h (root_one w H₀)

end NR15.Radius
