import NR53.Clusters
import NR53.VirtualSpan

/-! Normalizing the equation of each full component changes
neither of the two response spaces. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical Stages
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge
namespace Guide
variable (g : Guide E)

theorem scale_space (R : Hubs D H) (v : I → F) (S : Set H) (a : F) (b : a ≠ 0) :
    R.W (univ.filter (fun i => R.tag i ∈ S)) (a • v) =
      R.W (univ.filter (fun i => R.tag i ∈ S)) v := by
  have h (i : U) : i ∈ univ.filter (fun i => R.tag i ∈ S) ↔ R.tag i ∈ S := by simp
  rw [← virtual_span R _ S _ h,← virtual_span R _ S _ h]
  have e (x : Ext F (I → F)) : Wedge.readout R (a • v) x = a • Wedge.readout R v x := by
    simp only [Wedge.readout,Wedge.response,LinearMap.comp_apply,map_smul,
      LinearMap.smul_apply]
  ext x
  constructor
  · rintro ⟨y,t,rfl⟩
    exact ⟨a • y,Submodule.smul_mem _ _ t,by rw [map_smul,e]⟩
  · rintro ⟨y,t,rfl⟩
    exact ⟨a⁻¹ • y,Submodule.smul_mem _ _ t,by rw [e,map_smul,smul_inv_smul₀ b]⟩

def normLine (k : H) := (E.row k (g.pin k))⁻¹ • E.row k

theorem at_norm (h : E.full k) : g.normLine k (g.pin k) = 1 :=
  inv_mul_cancel₀ (g.atPin h)

theorem dot_norm (h : E.full k) (x : I → F) :
    g.normLine k ⬝ᵥ x = 0 ↔ E.row k ⬝ᵥ x = 0 := by
  simp [normLine,smul_dotProduct,g.atPin h]

def unitResolution : R.Resolution where
  together := E.together
  eqv := E.eqv
  full := E.full
  dark := E.dark
  singleton := E.singleton
  same := E.same
  inactive := E.inactive
  row := g.normLine
  agree := by
    intro k l h
    rw [normLine,normLine,E.agree h,g.group.mpr h]
  supported := by
    intro k i h
    simp [normLine,E.supported _ _ h]
  nonzero := by
    intro k v h
    have t := g.at_norm v
    rw [h,Pi.zero_apply] at t
    exact zero_ne_one t
  span := by
    intro x
    rw [E.span]
    exact and_congr (forall_congr' (fun k => forall_congr' (fun h =>
      (g.dot_norm h x).symm))) Iff.rfl
  inside := by
    intro k h x
    have e := scale_space R (E.row k) {l | E.together k l} _ (inv_ne_zero (g.atPin h))
    simp only [Set.mem_ofPred_eq] at e
    rw [g.dot_norm h, normLine,← E.inside h]
    exact Iff.of_eq (congrArg (fun W : Submodule F (I → F) => x ∈ W) e)
  source := E.source
  initial := E.initial
  pivot := E.pivot
  silent := E.silent
  separate h x m e z y b := E.separate h x m e z y ((g.dot_norm h _).mp b)

end Guide
end NR53.Skew.Hubs
