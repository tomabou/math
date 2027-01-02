import NR15.Capture.Plane
import NR15.Capture.Pull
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


namespace Planes
variable (c : Planes a X q)
include c
theorem stays (h : OnAxes (axes a) x) : OnAxes (axes a) (push (applyRows X) x) := by
  apply push_axes h
  rintro _ (⟨⟨i,b⟩,rfl⟩|⟨i,rfl⟩)
  · rw [rows_at,c.legs,Layout.peer_leg,map_add,map_smul,map_smul]
    apply OnAxes.add
    · exact .scale _ (by simpa using OnAxes.left (left_mem a (i,b)) (.unit (F:=F)))
    · exact .scale _ (by simpa using OnAxes.left (left_mem a (i,!b)) (.unit (F:=F)))
  rw [rows_at,c.units]
  simpa using OnAxes.left (right_mem a i) (.unit (F:=F))

theorem dual (i : Chart.Axis p) (j : Fin n) (w : j ∈ axes a) :
    ((coord F (a.leg i)).comp (applyRows X)) (axis F j) =
      ((q (a.leg i)).1 • coord F (a.leg i) +
        (q (a.peer (a.leg i))).2 • coord F (a.peer (a.leg i))) (axis F j) := by
  rw [LinearMap.comp_apply,rows_at,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  rcases w with ⟨z,rfl⟩ | ⟨u,rfl⟩
  · rw [c.legs]
    have h : a.leg i = a.peer (a.leg z) ↔ a.peer (a.leg i) = a.leg z := by
      constructor
      · intro e;rw [e,Chart.peer_invol a _]
      · intro e;rw [←e,Chart.peer_invol a _]
    simp only [coord,LinearMap.proj_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      axis,Pi.single_apply,h]
    congr 1
    · by_cases e : a.leg i = a.leg z
      · rw [e]
      · simp [e]
    · by_cases e : a.peer (a.leg i) = a.leg z
      · rw [e]
      · simp [e]
  · obtain ⟨i,b⟩ := i
    rw [c.units,Layout.peer_leg]
    simp [coord,axis,a.apart]

theorem inputs (h : OnAxes (axes a) x) (g : ∀ z, u (push (applyRows X) z) = v z) :
    input u (push (applyRows X) x) ∘ a.leg =
      Chart.rightMix a.peer q (input v x) ∘ a.leg := by
  funext i
  unfold input Chart.rightMix
  simp only [Function.comp_apply,cut_push,←g]
  rw [h.cut_eq (c.dual i)]
  simp [map_smul,map_add,LinearMap.add_apply]
end Planes

end NR15.Capture
