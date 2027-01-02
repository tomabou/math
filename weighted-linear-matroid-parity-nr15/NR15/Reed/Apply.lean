import NR15.Reed.Paint
import NR15.Tier.JdGate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reed


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Front NR15.Cedar
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l r d p : ℕ} [NeZero n]
  {x y : Tableau F} {i j : Fin n} {κ κ' : Replace.Packet F}
  {θ : Bool} {α β : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {μ : Fin n → Prop}


open NR15.Canopy NR53.Phys NR53.Phys.Roll NR53.Phys.Reader.Collect
variable {t u v b m : ℕ} {f g : Replace.Packet F} {a₀ : Entry F}
  {xs : List (Entry F)} {X Y : Refill.File F} {U : Set (Fin n)}
variable {a a' : Fin n → Fin n} {h h' : Fin n → Pile F}
open NR53.Repair NR53.Repair.Actual.Forest Matrix NR15.Pine
variable {i₀ : Fin n}


variable {K C U : Matrix (Fin n) (Fin n) F}

theorem changed (K V : Matrix (Fin n) (Fin n) F) :
    Uncut.change K (Matrix.toLin' Vᵀ) = transport V K := by
  ext i j
  simp only [Uncut.change,Matrix.of_apply,Matrix.toLin'_apply,Skew.axis,
    Matrix.mulVec_single_one,Matrix.col,Matrix.transpose_transpose]
  rw [Repair.transport,Matrix.mul_apply,Matrix.dotProduct_mulVec]
  rfl

theorem split (a : Reel.Orderly n f) (h : C = Uncut.change K (Old.basis n f f.1)) :
    C = transport (Reel.uncharged f μ f.1) (transport (Shoal.charged f μ) K) := by
  rw [h,Reel.basis,changed,a.factor μ,transport_comp]
  rfl

theorem recover (a : Reel.Orderly n f) (h : C = Uncut.change K (Old.basis n f f.1))
    (p : transport (Reel.uncharged f μ f.1) U = C) :
    U = transport (Shoal.charged f μ) K := by
  have v := congrArg (transport (Reel.uncharged f μ f.1)⁻¹) (p.trans (split (μ:=μ) a h))
  have u := unit (μ:=μ) a le_rfl
  simp only [transport_comp,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp u),
    Matrix.one_mul,transport_one] at v
  exact v


end NR15.Reed
