import NR15.Capture.Flip
import NR15.Capture.Parallel
import NR15.Capture.Axes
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


theorem leg_change (u : Test) (a : Layout p S n) (x : W) (J V : Selection p) (T : Selection r) :
    let y := (toggle F (a.used V T)).symm x
    Chart.coeff (J ∆ V) (input (turn (a.used V T) u) x ∘ a.leg)
        (output (turn (a.used V T) u) x ∘ a.leg) =
      Chart.coeff J (input u y ∘ a.leg) (output u y ∘ a.leg) := by
  intro y
  funext i
  obtain ⟨h,g⟩ := rotated u (a.fresh V T) x (a.leg i)
  simp only [Chart.coeff,Function.comp_apply,h,g,Chart.leg]
  by_cases q : i.1 ∈ J <;> by_cases e : i.1 ∈ V <;>
    simp [mem_symmDiff,q,e,y]

theorem unit_change (u : Test) (V : Selection p) (s : T ⊆ S)
    (h : OnAxes (axes (a.restrict s)) x) :
    Chart.units (a.restrict s) (output (turn (a.used V T) u) x) =
      Chart.units a (output u ((toggle F (a.used V T)).symm x)) := by
  funext j
  by_cases g : j ∈ S
  · obtain ⟨k,l⟩ := rotated u (a.fresh V T) x (a.unit ⟨j,g⟩)
    simp only [Chart.unit] at k l
    by_cases d : j ∈ T
    · simp only [Chart.units,dite_eq_left d,dite_eq_left g]
      simp [d] at l;exact l
    · have b := zero_input (turn (a.used V T) u) h (missing s ⟨j,g⟩ d)
      rw [k] at b
      simp [d] at b
      simp only [Chart.units,dite_eq_right d,dite_eq_left g];exact b.symm
  simp [Chart.units,g,show j ∉ T from fun e => g (s e)]

theorem Curve.rotate (e : Curve A J a u) (s : T ⊆ S) (V : Selection p) :
    Curve A (J ∆ V) (a.restrict s) (turn (a.used V T) u) := by
  intro x h
  rw [show (a.restrict s).leg = a.leg from rfl,leg_change,unit_change u V s h]
  exact e _ (toggle_closed (mono h (reduced s)) (included a V T))

theorem Saved.rotate (e : Saved A J a u D) (s : T ⊆ S)
    (g : ∀ x, u ((toggle F (a.used V T)).symm x) ≠ 0 ↔ v x ≠ 0) :
    Saved A (J ∆ V) (a.restrict s) v D := by
  obtain ⟨U,h,k⟩ := e
  refine ⟨U,h,(k.rotate s V).parallel ?_⟩
  intro x;simpa [turn] using g x

end NR15.Capture
