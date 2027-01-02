import NR53.FrontMany

/-! Remove the two isolated source coordinates from a successful
test. The remaining physical coordinates form a regular principal
block, and conversely any such block is reported. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset
variable {F I J U H : Type} [Field F] [Fintype I] {A : Matrix I I F}
  {c z : I → F} {g : I → Prop} {i j : I}

variable [DecidableEq I] {D : Family F I U} {R : Hubs D H}

structure AllGates (D : Family F I U) (g : I → Prop) : Prop where
  silent : IsolatedRows D.B g
  onGate : ∀ i, g i → D.c i = 1
  offGate : ∀ i, ¬g i → D.c i = 0

def TwoGates (R : Hubs D H) (g : I → Prop) (T : Finset U) :=
  AwayKernel (D.B.submatrix (R.port T) (R.port T)) (g ∘ R.port T) ∧
    ∃ i j, R.port T i ≠ R.port T j ∧ ∀ l, g (R.port T l) ↔ l = i ∨ l = j

namespace AllGates
variable (a : AllGates D g)
include a

theorem select (T : Finset U) (v : g i) :
    Gates (D.B.submatrix (R.port T) (R.port T)) (D.c ∘ R.port T)
      (axis F i ∘ R.port T) (g ∘ R.port T) := by
  refine ⟨fun k e l => a.silent _ e _,?_,?_⟩
  · intro k e
    refine ⟨a.onGate _ e,?_⟩
    by_cases u : R.port T k = i <;> simp [axis,u]
  · intro k e
    refine ⟨a.offGate _ e,?_⟩
    have u : R.port T k ≠ i := fun p => e (show g (R.port T k) by rwa [p])
    simp [axis,u]

theorem gate_iff (T : Finset U) :
    (∃ i, D.c i ≠ 0 ∧ R.success (axis F i) T) ↔ TwoGates R g T := by
  constructor
  · rintro ⟨i,b,q⟩
    have v : g i := by by_contra w; exact b (a.offGate i w)
    obtain ⟨e,j,k,z,d,u⟩ := ((a.select (R := R) T v).criterion (D.form.pull _)).mp q
    refine ⟨e,j,k,?_,u⟩
    intro h
    exact one_ne_zero (z.symm.trans ((congrArg (axis F i) h).trans d))
  · rintro ⟨e,j,k,w,u⟩
    have v := (u j).mpr (Or.inl rfl)
    refine ⟨_,(a.onGate _ v).trans_ne one_ne_zero,?_⟩
    exact ((a.select (R := R) T v).criterion (D.form.pull _)).mpr
      ⟨e,j,k,by simp [axis],by simp [axis,w.symm],u⟩

end AllGates
end NR53.Skew

namespace NR53.Front
open Skew
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] [Fintype H] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Data F} {g : Fin n → Prop}

end NR53.Front
