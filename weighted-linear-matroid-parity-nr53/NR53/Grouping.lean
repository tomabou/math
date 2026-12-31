import NR53.Visibility

/-! At saturation no full component is split between two stored pins.
The stored equation, restricted to that component, has the exact
projective coordinates of the mathematical equation. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H}

def line (R : Hubs D H) (M : Table F H I) (k : H) :=
  slice (R.leader M ∘ R.ofAxis) (R.leader M k) (M k).entry

namespace Sealed
variable [Fintype H] (s : Sealed E M L)
include s

theorem blocks_line (k : H) : R.Blocks univ D.c (R.line M k) := by
  rw [s.exact_test]
  apply s.restrict
  intro i a h
  rw [← s.board.eq h]
  exact s.gate _ a

omit [Fintype H] in
theorem line_pin (a : (M k).live) : R.line M k (M k).pin ≠ 0 := by
  have e : M (R.ofAxis (M k).pin) = M k := s.board.anchor _
  have q : R.leader M (R.ofAxis (M k).pin) = R.leader M k :=
    congrArg (fun r : Cell F I => R.ofAxis r.pin) e
  simpa [line,slice,q] using s.board.nonzero _ a

theorem scale (a : (M k).live) (b : E.full k) :
    ∃ c : F, c ≠ 0 ∧ R.line M k = c • E.row k := by
  obtain ⟨c,u,h⟩ := E.full_signal b
    (fun x p v => (dotProduct_comm ..).trans
      ((R.blocks_iff ..).mp (s.blocks_line k) x (E.in_space b p v)))
    (s.board.refines k) (s.line_pin a)
  refine ⟨c,u,funext fun i => ?_⟩
  by_cases m : E.together k (R.ofAxis i)
  · exact h i m
  · have q : R.leader M (R.ofAxis i) ≠ R.leader M k :=
      fun e => m (s.board.same (s.board.eq e.symm))
    simp [line,slice,q,E.supported _ _ m]

theorem merged (v : E.Visible) :
    M k = M l ↔ E.together k l := by
  refine ⟨s.board.same,fun h => ?_⟩
  by_cases e : E.full k
  · have f := (E.same h).mp e
    have a := s.board.touched _ ((s.status v).mpr e)
    have b := s.board.touched _ ((s.status v).mpr f)
    obtain ⟨c,u,p⟩ := s.scale a e
    obtain ⟨d,_,q⟩ := s.scale b f
    have n : E.row l (M l).pin ≠ 0 := by
      intro z
      exact s.line_pin b (by rw [q,Pi.smul_apply,z,smul_zero])
    have m : R.line M k (M l).pin ≠ 0 := by
      rw [p,E.agree h,Pi.smul_apply]
      exact mul_ne_zero u n
    have g : R.leader M (R.ofAxis (M l).pin) = R.leader M k := by
      by_contra y
      exact m (by simp [line,slice,y])
    exact (s.board.eq g.symm).trans (s.board.anchor l)
  · exact congrArg M (E.singleton h e)

theorem same_pin (v : E.Visible) :
    (M k).pin = (M l).pin ↔ E.together k l := by
  rw [← s.merged v]
  exact ⟨fun h => s.board.eq (congrArg R.ofAxis h),fun h => congrArg Cell.pin h⟩

end Sealed
end NR53.Skew.Hubs
