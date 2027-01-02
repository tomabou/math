import NR15.Capture.Row
import NR53.ReleaseAxes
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


variable {f : (Fin n → F) →ₗ[F] (Fin n → F)} {e : Fin n ≃ Fin n} {a' : Layout p S n}

theorem push_axes (h : OnAxes L x) {M : Set (Fin n)}
    (g : ∀ i ∈ L, OnAxes M (gen F (f (axis F i)))) :
    OnAxes M (push f x) := by
  induction h with
  | unit => rw [map_one];exact .unit
  | zero => rw [map_zero];exact .zero
  | add _ _ a b => rw [map_add];exact .add a b
  | scale c _ a => rw [map_smul];exact .scale c a
  | left u _ a =>
    rw [map_mul,basisElt,push_gen]
    exact (g _ u).product a

theorem rename_axes (a₁ : ∀ i, e (a'.leg i) = a.leg i)
    (a₂ : ∀ i, e (a'.unit i) = a.unit i) (h : OnAxes (axes a') x)
    (s : ∀ i, f (axis F i) = axis F (e i)) : OnAxes (axes a) (push f x) := by
  apply push_axes h
  intro i g
  have y : e i ∈ axes a := by
    rcases g with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [a₁];exact left_mem a _
    · rw [a₂];exact right_mem a _
  rw [s]
  simpa using OnAxes.left y (.unit (F:=F))

theorem remap (s : ∀ i, f (axis F i) = axis F (e i))
    (g : ∀ x, u (push f x) = v x) (x : W) (i : Fin n) :
    input u (push f x) (e i) = input v x i ∧ output u (push f x) (e i) = output v x i := by
  have e₁ : (coord F (e i)).comp f = coord F i := by
    apply Spin.coordinates
    intro j;rw [LinearMap.comp_apply,s];simp [coord,axis,Pi.single_apply]
  unfold input output
  rw [cut_push,e₁,g,basisElt,←s,←push_gen,←map_mul,g]
  exact ⟨rfl,rfl⟩

theorem Saved.rename (h : Saved A J a u D)
    (a₁ : ∀ i, e (a'.leg i) = a.leg i) (a₂ : ∀ i, e (a'.unit i) = a.unit i)
    (s : ∀ i, f (axis F i) = axis F (e i))
    (g : ∀ x, u (push f x) = v x) : Saved A J a' v D := by
  obtain ⟨U,q,d⟩ := h
  refine ⟨U,q,fun x y => ?_⟩
  have r := d _ (rename_axes a₁ a₂ y s)
  have op : output u (push f x) ∘ a.leg = output v x ∘ a'.leg :=
    funext fun i => by rw [Function.comp_apply,←a₁];exact (remap s g _ _).2
  have ip : input u (push f x) ∘ a.leg = input v x ∘ a'.leg :=
    funext fun i => by rw [Function.comp_apply,←a₁];exact (remap s g _ _).1
  have un : Chart.units a (output u (push f x)) = Chart.units a' (output v x) := by
    funext j
    unfold Chart.units
    split
    · rw [←a₂];exact (remap s g _ _).2
    · rfl
  rwa [ip,op,un] at r

end NR15.Capture
