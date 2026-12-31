import NR53.WideLabSurveyInput
import NR53.CableStored

/-! Reconstruction of the full, uncompressed logical output. -/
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

theorem Runs.survey_stored (h : Runs x e y g cut len lag)
    (d : Survey x e s π K Z)
    (m : Reuses x e s Z y.count cut len) : Stored x e y cut len (y.collect lag) := by
  have f (o) (w : o < x.count) :
      (x.next e).flags o =
      ((x.solve.1.1 o).1,(fun _ => 0),(x.actions o).2.1,(x.actions o).2.2,(x.actions o).1) :=
    by change x.newFlags o = _;rw [Job.newFlags,tab_in _ _ w]
  refine ⟨h.survey_charge d m,?_,?_,?_⟩
  · intro k w j u
    rw [f _ ((Nat.add_le_add_left u _).trans_lt (h.top w))]
    exact h.survey_address d m w u
  · intro k w j u
    rw [f _ ((Nat.add_le_add_left u _).trans_lt (h.top w))]
    obtain ⟨a,c⟩ := h.survey_steady d m w
    have t := (h.survey_schedule d w).target
    simp only [Job.together,tab_in _ _ w] at t
    rw [t]
    exact c.targetPrice u
  intro k w j u i
  have r := (Nat.add_le_add_left u (cut k)).trans_lt (h.top w)
  obtain ⟨_,a,t⟩ := d.point r
  have addr : (x.solve.1.1 (cut k+j)).1 = (e a).val := t.selected
  rw [h.survey_read d m w u i a addr]
  change axis F i a - (x.solve.1.1 (cut k+j)).2 (e i).val =
    rectangle x.count x.width x.newCols (cut k+j) (e i).val
  rw [rectangle_in _ r (e i).isLt,Job.newCols,rectangle_in _ r (e i).isLt,addr,unit_at]

end NR53.Postorder
