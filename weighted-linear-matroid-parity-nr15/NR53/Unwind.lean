import NR53.Locked

/-! Return to the original coordinates by an invertible map on
each full component. No matrix is needed for the passive parts. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {t : U → F} {k l : H} {x z : I → F}

def Family.Z (D : Family F I U) (t : U → F) : Submodule F (I → F) where
  carrier := {x | D.Generates t x}
  zero_mem' := fun z _ _ => dotProduct_zero _
  add_mem' := by
    intro x y a b z p q
    rw [dotProduct_add,a z p q,b z p q,zero_add]
  smul_mem' := by
    intro a x h z p q
    rw [dotProduct_smul,h z p q,smul_zero]

namespace Hubs

def Target (R : Hubs D H) (t : U → F) (x : I → F) :=
  (∀ k, R.Full t k → R.cut t k x ⬝ᵥ R.normal t k = 0) ∧
    (∀ k, ¬R.Full t k → R.Line t k (R.cut t k x))

def undo (R : Hubs D H) (t : U → F) (k : H) :=
  if R.Full t k then (R.inner t k)⁻¹ else 1

def unwind (R : Hubs D H) (t : U → F) : (I → F) →ₗ[F] (I → F) where
  toFun := fun x i => (R.undo t (R.ofAxis i) *ᵥ R.cut t (R.ofAxis i) x) i
  map_add' := by intro x y; ext i; simp [cut_add,mulVec_add]
  map_smul' := by intro a x; ext i; simp [cut_smul,mulVec_smul]

theorem Linked.inner (e : R.Linked t k l) : R.inner t k = R.inner t l := by
  apply Matrix.mulVec_injective
  funext v
  rw [inner_action,inner_action,e.cut]

variable [Infinite F] (g : D.Generic t)
include g
theorem Linked.undo (e : R.Linked t k l) : R.undo t k = R.undo t l := by
  simp only [Hubs.undo,e.full g,e.inner]

theorem cut_unwind (R : Hubs D H) (k : H) (x : I → F) :
    R.cut t k (R.unwind t x) = R.undo t k *ᵥ R.cut t k x := by
  have a : R.Here t k (R.undo t k *ᵥ R.cut t k x) := by
    rw [undo]
    split
    · exact R.inner_out t k (by rw [R.pull_normal g]; exact R.localize _ _ _)
    · rw [one_mulVec]; exact R.localize _ _ _
  ext i
  rw [cut]
  split
  next h =>
    change (R.undo t (R.ofAxis i) *ᵥ R.cut t (R.ofAxis i) x) i = _
    rw [← h.undo g,← h.cut]
  next h => exact (a i h).symm

theorem unwind_inj (R : Hubs D H) : Function.Injective (R.unwind t) := by
  intro x y e
  apply R.cut_ext t
  intro k
  have a := congrArg (R.cut t k) e
  rw [cut_unwind g,cut_unwind g,undo] at a
  split at a
  · exact (R.inner_regular k g).inv.inject a
  · simpa only [one_mulVec] using a

theorem Target.pull (a : R.Target t x) : D.Generates t (R.unwind t x) := by
  apply Space.enough (R := R) _ g
  constructor
  · intro k h
    rw [cut_unwind g,undo,ite_eq_left h,← normal_test R g k,R.pull_normal g k]
    exact a.1 k h
  · intro k h
    rw [cut_unwind g,undo,ite_eq_right h,one_mulVec]
    exact a.2 k h

theorem maps_to (R : Hubs D H) (p : D.Generates t x) :
    R.Target t (D.pass t *ᵥ x) :=
  ⟨fun _ h => h.transfer g p,fun _ h => locked_transfer g h p⟩

end Hubs
end NR53.Skew
