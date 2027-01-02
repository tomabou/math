import NR53.DelayedFacts
import NR53.Unite
import NR53.DelayedLines

/-! The group union preserves permission and only moves parent times downwards. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x z : I → F}
namespace Delayed
variable {A : Set I} {T S : Finset U} {μ : H → H} {q : I → F}

section
variable {σ : I → ℕ} {n t : ℕ} {y : I → F} {a : H}
variable {d : I → Prop}

structure Fuse (E : R.Resolution) (M : Table F H I) (a : H) (d : I → Prop) : Prop where
  valid : Sheet E M
  left : (M a).live
  retained : hit M d a
  known : ∀ {k}, hit M d k → (M k).live
  earlier : ∀ {k}, hit M d k → (M a).time ≤ (M k).time
  joins : ∀ {k}, hit M d k → E.together k a
  active : E.full a

namespace Fuse
variable (m : Fuse E M a d)
include m

theorem origin (k : H) : E.together k (fromCell M a d k) := by
  rw [fromCell]
  split
  next h => exact m.joins h
  · exact E.eqv.refl _

theorem live (k : H) : (merge M a d k).live ↔ (M k).live := by
  rw [merge]
  split
  next h => exact ⟨fun _ => m.known h,fun _ => m.left⟩
  · rfl

theorem le (k : H) : (merge M a d k).time ≤ (M k).time := by
  rw [merge]
  split
  next h => exact m.earlier h
  · exact le_rfl

theorem valid_after : Sheet E (merge M a d) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro k
    rw [Compatible.leader_eq,merge_congr (m.valid.anchor _)]
    rw [fromCell]
    split
    next h => rw [merge,merge,ite_eq_left m.retained,ite_eq_left h]
    · rfl
  · intro k w
    rw [Compatible.leader_eq]
    rw [merge] at w
    rw [fromCell]
    split at w
    next h => exact (w trivial).elim
    next h => rw [ite_eq_right h]; exact m.valid.alone k w
  · intro k
    rw [merge]; split
    · exact fun _ => m.left
    · exact m.valid.touched k
  · intro k
    rw [merge]; split
    · exact fun _ u => False.elim (u trivial)
    · exact m.valid.distinct k
  · intro k
    rw [Compatible.leader_eq]
    exact E.eqv.trans (m.origin k) (m.valid.refines _)
  · intro k h; exact m.valid.bright _ ((m.live k).mp h)
  · intro k
    rw [merge]; split
    next h => exact fun _ => (E.same (m.joins h)).mpr m.active
    · exact m.valid.large k

theorem retains {i : I} (u : R.permits M i) : R.permits (merge M a d) i := by
  refine ⟨(m.live _).mpr u.1,?_⟩
  simp only [merge]
  split
  next h =>
    change if True then i ≠ (M a).pin else _
    rw [ite_eq_left trivial]
    rintro rfl
    exact m.valid.passive a u
  · exact u.2

end Fuse

end

/-! Merging groups with any tied earliest choice is compatible with every earlier issued vector. -/
section
variable {σ : I → ℕ} {m n t : ℕ} {y : I → F} {a : H}
namespace Frame
variable (b : Frame E M L σ)

include b

theorem merged {d : I → Prop} (f : Fuse E M a d) : Frame E (merge M a d) L σ := by
  refine ⟨f.valid_after,b.toBook,?_,fun _ u => f.retains (b.permits _ u),
    fun _ u => lt_of_le_of_lt (f.le _) (b.early _ u),
    fun _ u _ p => merge_congr (b.inner _ u _ p),?_,
    fun _ u _ v p => merge_congr (b.linked _ u _ v p)⟩
  · intro k
    rw [merge]
    split
    · exact b.parent a
    · exact b.parent k
  · intro i u
    rw [merge]
    split
    · exact fun h => False.elim (h trivial)
    · exact b.narrow i u

end Frame
end

end Delayed

end NR53.Skew.Hubs
