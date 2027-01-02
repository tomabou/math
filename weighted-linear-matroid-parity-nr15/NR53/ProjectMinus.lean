import NR53.ProjectIdentity
import NR53.ShearForm

/-! The minus direction is an actual inverse column of the equal-price shear. Its support remains in the same old part even if both arguments are lifted. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {V G : Type} [Fintype V] {C : Family F I V} {S : Hubs C G}
  {g : Guide E}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge
variable {J H' : Type} [Fintype J] {T : Family F I J} {Y : Hubs T H'}
  {x y z : I → F}
variable {r s : I → ℤ} {f : I → I} {m : I → F}
  {L : (I → F) →ₗ[F] (I → F)} {a : I → G}

def backward (p : I → ℤ) (f : I → I) (m : I → F) :=
  offsetMap f (-supportAt p f m)

theorem pull_back (h : Shear p s f m L) (i : I) :
    offsetMap f (supportAt p f m) (backward p f m (axis F i)) = axis F i := by
  have z : supportAt p f m (f i) = 0 := by simp [supportAt,h.pinned]
  rw [backward,offset_axis,map_add,map_smul,offset_axis,offset_axis,z]
  simp

theorem back_pull (h : Shear p s f m L) (i : I) :
    backward p f m (offsetMap f (supportAt p f m) (axis F i)) = axis F i := by
  have z : supportAt p f m (f i) = 0 := by simp [supportAt,h.pinned]
  rw [offset_axis,map_add,map_smul,backward,offset_axis,offset_axis]
  simp [z]

theorem pull_iso (h : Shear p s f m L) :
    Function.LeftInverse (offsetMap f (supportAt p f m)) (backward p f m) ∧
    Function.LeftInverse (backward p f m) (offsetMap f (supportAt p f m)) := by
  constructor <;> intro y <;> rw [← columns y] <;>
    simp only [map_sum,map_smul,pull_back h,back_pull h]

theorem same_owner (k : ∀ i, a (f i) = a i)
    (e : offsetMap f m y i ≠ 0) : ∃ j, a i = a j ∧ y j ≠ 0 := by
  rw [offsetMap,Matrix.toLin'_apply,mulVec,dotProduct] at e
  obtain ⟨j,_,q⟩ := exists_ne_zero_of_sum_ne_zero e
  obtain ⟨r,b⟩ := mul_ne_zero_iff.mp q
  refine ⟨j,?_,b⟩
  by_cases t : i = j
  · rw [t]
  by_cases v : i = f j
  · rw [v,k]
  exact (r (by simp [axis,t,v])).elim

theorem Apart.offset (d : Apart a x y) (k : ∀ i, a (f i) = a i) (m : I → F) :
    Apart a x (offsetMap f m y) := by
  intro i j v t
  obtain ⟨l,g,h⟩ := same_owner k t
  rw [g]; exact d _ _ v h

theorem Apart.back (d : Apart S.ofAxis x y) (p : I → ℤ) (m : I → F) :
    Apart S.ofAxis x (backward p (Wedge.home S) m y) :=
  d.offset (f:=Wedge.home S) (fun i => S.own (S.ofAxis i)) _

end NR53.Skew.Hubs
