import NR53.PostReturn
import NR53.WideLabUpperEvidence
import NR53.CableRatio

/-! The truncated replacement vector is confined to its input mask. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder
open Finset Matrix Module Skew Wedge Wedge.Spin Nested
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {o j t : ℕ}

variable {x : Job F} {e : I ≃ Fin x.width}
  {Δ : Set I} {Z W : List I} {K A : Form F (I → F)} {π p s : I → ℤ}
  {α : Structure I} {P₀ : FamilyOut F I} {r : Bool}
  {A₀ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
open Replace
variable {y : Job F} {g : I ≃ Fin y.width} {cut len : ℕ → ℕ} {lag : Grid ℤ}
  {k b : ℕ} {a i : I}
variable {d : ℕ}

theorem Survey.new_small (v : Survey x e s π K Z) (u : o < x.count) (i : I)
    (q : (x.flags o).2.2.2.2 (e i).val ≠ true) : x.newCols o (e i).val = 0 := by
  obtain ⟨j,a,p⟩ := v.point u
  have h : (x.session e).uncut o i = 0 := by
    by_contra y
    exact q ((p.area i).mpr (p.inside i y))
  have y := p.ratio_at i
  rw [h,zero_div,ite_self] at y
  have c : (x.solve.1.1 o).1 = (e a).val := p.selected
  rw [Job.newCols,rectangle_in _ u (e i).isLt,c,Replace.unit_at F e a i]
  exact y

end NR53.Postorder
