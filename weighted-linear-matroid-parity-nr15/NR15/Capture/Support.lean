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


theorem Curve.support (h : Curve A J a u)
    (z : ∀ x, OnAxes (axes a) x → u x = v x) : Curve A J a v := by
  intro x l
  have op : output u x ∘ a.leg = output v x ∘ a.leg :=
    funext fun i => z _ (l.left (left_mem a i))
  have ip : input u x ∘ a.leg = input v x ∘ a.leg :=
    funext fun i => z _ (l.remove _)
  have y : Chart.units a (output u x) = Chart.units a (output v x) := by
    funext i
    unfold Chart.units
    split
    · exact z _ (l.left (right_mem a _))
    · rfl
  rw [←ip,←op,←y]
  exact h x l

theorem Saved.support (h : Saved A J a u D)
    (z : ∀ x, OnAxes (axes a) x → u x = v x) : Saved A J a v D := by
  obtain ⟨U,p,q⟩ := h
  exact ⟨U,p,q.support z⟩

end NR15.Capture
