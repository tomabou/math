import NR53.WideLabSurveySize

/-! An explicit linear storage bound and rectangular arithmetic budget. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
namespace Wave
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}

open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D : ℕ}
open Rounds Contacts.Remap
variable {m U : ℕ} {δ : ℝ}

structure Allowed (x : Wave F) (M : Mem (Pile F)) (m U : ℕ) : Prop where
  dimension : 0 < m
  maximum : m ≤ U
  width : x.width ≤ U
  linear : x.old.1 ≤ 100*U
  height : x.height ≤ 3*m
  inputs : ∃ D Z, Eligible x M D Z ∧ logFactor D ≤ 8*logFactor (200*U)
  valid : Runs.Short.Sound x.shrink x.notes x.mapAt

theorem Allowed.space (p : Allowed x M m U) (k : logFactor D ≤ 8*logFactor (200*U)) :
    ArchiveSpace (100*m) (200*U) x.width (6*m) x.old.1 D := by
  have a := p.dimension
  have b := p.maximum
  have c := p.width
  refine ⟨by omega,by omega,by omega,by omega,?_,k⟩
  exact p.linear.trans ((show 100*U ≤ 165*(200*U) by omega).trans
    (Nat.le_mul_of_pos_right _ (logFactor_pos _)))

def allowance (δ : ℝ) (m U : ℕ) := trimmedPage δ (100*m) (200*U)

theorem Allowed.min (p : Allowed x M m U) (e : 0 < δ) : 1 ≤ allowance δ m U := by
  obtain ⟨_,_,_,z⟩ := p.inputs
  exact invoice_positive (p.space z) e

theorem Allowed.flip (p : Allowed x M m U) (e : 0 < δ) :
    WideChoice.tariff (9/4+δ) x.height x.width ≤ allowance δ m U := by
  obtain ⟨_,_,_,z⟩ := p.inputs
  exact product_cover (by have := p.height;omega) (p.space z) e

theorem Allowed.width_le (p : Allowed x M m U) (e : 0 < δ) :
    (x.width:ℝ) ≤ allowance δ m U := by
  obtain ⟨_,_,_,z⟩ := p.inputs
  exact (Nat.cast_le.mpr (p.width.trans (by omega : U ≤ 200*U))).trans
    ((p.space z).short e)

theorem Allowed.area (p : Allowed x M m U) (e : 0 < δ) :
    (x.height:ℝ)*x.width ≤ allowance δ m U := by
  obtain ⟨_,_,_,z⟩ := p.inputs
  exact (mul_le_mul (Nat.cast_le.mpr (by have := p.height;omega : x.height ≤ 100*m))
    (Nat.cast_le.mpr (by have := p.width;omega : x.width ≤ 200*U))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans ((p.space z).rectangle e)

end Wave
end NR53.Branched.UpperFile
