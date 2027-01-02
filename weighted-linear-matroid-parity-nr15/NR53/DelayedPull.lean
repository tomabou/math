import NR53.DelayedMerged
import NR53.DelayedPressure
import NR53.Constellation

/-! The sole parent of a candidate under pressure identifies a distinct earlier group. The executable rule only needs the parent pointer and the two current group handles. -/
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

variable {σ : I → ℕ} {m n t : ℕ} {y : I → F} {a : H}

def two (R : Hubs D H) (M : Table F H I) (i j : I) (p : I) :=
  p = R.label M i ∨ p = R.label M j

def pull (R : Hubs D H) (M : Table F H I) (i j : I) : Table F H I :=
  merge M (R.ofAxis j) (two R M i j)

omit [Fintype U] in
theorem pull_at : pull R M i j (R.ofAxis i) = {M (R.ofAxis j) with wide := True} :=
  ite_eq_left (Or.inl rfl : hit M (two R M i j) (R.ofAxis i))

namespace Frame
variable (b : Frame E M L σ)
include b

theorem pull_fuse (p : R.permits M i) (v : Pressure D R M L σ i) (c : L.used j)
    (e : σ j = (M (R.ofAxis i)).time) :
    Fuse E M (R.ofAxis j) (two R M i j) := by
  obtain ⟨w,j',c',e',t⟩ := b.through_parent p v
  have eq : j' = j := b.unique c' c (e'.trans e.symm)
  subst j'
  have f (k : H) (a : hit M (two R M i j) k) :
      (M k).live ∧ (M (R.ofAxis j)).time ≤ (M k).time ∧ E.together k (R.ofAxis j) := by
    rcases a with a|a
    · have h : M k = M (R.ofAxis i) := b.pin_eq a
      rw [h]; exact ⟨p.1,(b.early j c).le.trans_eq e,E.eqv.trans (b.same h) t⟩
    · have h : M k = M (R.ofAxis j) := b.pin_eq a
      rw [h];exact ⟨(b.permits _ c).1,le_rfl,b.same h⟩
  exact ⟨b.toSheet,(b.permits _ c).1,Or.inr rfl,fun {_} a => (f _ a).1,
    fun {_} a => (f _ a).2.1,fun {_} a => (f _ a).2.2,(E.same t).mp w⟩

end Frame

end Delayed
end NR53.Skew.Hubs
