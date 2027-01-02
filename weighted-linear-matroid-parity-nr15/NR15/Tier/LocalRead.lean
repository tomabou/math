import NR15.Tier.PhysicalStep
import NR53.ProjectMinus

/-! Factor the actual readout into one ordinary test followed by
an injective change of coordinates. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Tree
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags
variable {F I J : Type} [Field F] [DecidableEq I] [DecidableEq J]

theorem read_focus (j : I) (y : Channel F I) :
    response (coord F j) (focus j y) = response (coord F j) y := by
  have q : response (coord F j) (1 : Channel F I) = 0 := by simp [response]
  rw [focus_def,map_add,map_smul,q,smul_zero,zero_add]
  exact spoke_read _ _ (response_zero _)

omit [DecidableEq I] [DecidableEq J] in
theorem read_push (f : Dual F (I → F)) (L : (J → F) →ₗ[F] (I → F))
    (y : Channel F J) :
    response f (Wedge.push L y) = L (response (f.comp L) y) := by
  rw [response,response,LinearMap.comp_apply,cut_push,first_push,LinearMap.comp_apply]

variable {n : ℕ} {p s : Fin n → ℤ} {h : Fin n → Pile F}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  (z : Layer R p s h P) (k : H)

def trial := (coord F (R.hub k)).comp z.L₀

def localRead := (response (trial z k)).comp (contact z).C

theorem read_eq (y : Channel F (Fin n)) :
    readAt (R.hub k) (meld z k) y = z.L₀ (localRead z k y) := by
  rw [readAt,LinearMap.comp_apply,meld,LinearMap.comp_apply,read_focus,
    LinearMap.comp_apply,AlgHom.toLinearMap_apply,read_push]
  rfl

theorem shear_injective : Function.Injective z.L₀ := (pull_iso z.shear).2.injective

theorem trial_axis (i : Fin n) :
    trial z k (axis F i) = if i = R.hub k then 1 else
      if R.ofAxis i = k ∧ Drain.before R p h (R.hub k) = Drain.before R p h i then
        z.coeff i else 0 := by
  rw [trial,LinearMap.comp_apply,Peel.L₀,offset_axis,map_add,map_smul]
  by_cases e : i = R.hub k
  · subst i
    have q : z.coeff (R.hub k) = 0 := by
      simpa [Wedge.home,R.own] using z.shear.pinned (R.hub k)
    simp [supportAt,q,coord,axis]
  by_cases g : R.ofAxis i = k
  · simp [e,g,supportAt,Wedge.home,coord,axis,Ne.symm e]
  have m : R.hub k ≠ R.hub (R.ofAxis i) := by
    intro v
    apply g
    exact (R.own _).symm.trans ((congrArg R.ofAxis v.symm).trans (R.own _))
  simp [e,g,supportAt,Wedge.home,coord,axis,Ne.symm e,m]

theorem trial_hub : trial z k (axis F (R.hub k)) = 1 := by rw [trial_axis,ite_eq_left rfl]

theorem contact_axis (i j : Fin n) :
    (contact z).val (axis F i) (axis F j) =
      if Drain.before R p h i + Drain.before R p h j = 0 then z.K i j else 0 := by
  rw [contact,exactForm,matrix_at,tightMatrix,of_apply,matrix_at]

end NR15.Tier.Tree
