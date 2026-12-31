import NR53.DelayedRanked
import NR53.AgeParent

/-! Extract the passive axis hit by the initial scan, with any admissible choice of full-group pivot. No visibility hypothesis is needed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x : I → F}
variable {s t : State F H I} {S : Finset I} {n : ℕ} {p : H → I}

namespace Sealed
variable [Fintype H] (u : Sealed E M L)
include u
open Guide EndTime

theorem age_merged (a : (M k).live) (b : (M l).live) :
    M k = M l ↔ E.together k l := by
  refine ⟨u.board.same,fun h => ?_⟩
  by_cases e : E.full k
  · have f := (E.same h).mp e
    obtain ⟨c,t,p⟩ := u.scale a e
    obtain ⟨d,_,q⟩ := u.scale b f
    have n : E.row l (M l).pin ≠ 0 := by
      intro z
      exact u.line_pin b (by rw [q,Pi.smul_apply,z,smul_zero])
    have m : R.line M k (M l).pin ≠ 0 := by
      rw [p,E.agree h,Pi.smul_apply]
      exact mul_ne_zero t n
    have g : R.leader M (R.ofAxis (M l).pin) = R.leader M k := by
      by_contra y
      exact m (by simp [line,slice,y])
    exact (u.board.eq g.symm).trans (u.board.anchor l)
  · exact congrArg M (E.singleton h e)

variable (g : Guide E)
include g

theorem age_live (a : g.active i) : (M (R.ofAxis i)).live := by
  obtain ⟨j,v,t⟩ := g.used_by u a
  rw [u.inner _ v _ t]
  exact (u.permits _ v).1

theorem age_witness (a : g.active i) :
    ∃ j, g.point j = g.point i ∧ g.velocity j = 1 ∧ g.vec j = axis F j ∧
      (M (R.ofAxis i)).entry j ≠ 0 := by
  have h := u.age_live g a
  by_cases e : E.full (R.ofAxis i)
  · obtain ⟨c,d,r⟩ := u.scale h e
    have nz : R.line M (R.ofAxis i) (g.point i) ≠ 0 := by
      rw [r,Pi.smul_apply]
      exact mul_ne_zero d (g.atPin e)
    have z : R.leader M (R.ofAxis (g.point i)) = R.leader M (R.ofAxis i) := by
      by_contra t
      exact nz (by simp [line,slice,t])
    have b := (E.same (u.board.same (u.board.eq z))).mpr e
    have p : g.point (g.point i) = g.point i := g.pin_eq e
    have t : ¬g.active (g.point i) := by rw [active,ite_eq_left b];exact fun q => q p.symm
    have u₁ : ¬E.dark (R.ofAxis (g.point i)) := fun m => E.inactive m b
    refine ⟨g.point i,p,by rw [velocity,ite_eq_right t,ite_eq_right u₁],g.vector_pin e,?_⟩
    simpa [line,slice,z] using nz
  · let j := (M (R.ofAxis i)).pin
    have y : ¬(M (R.ofAxis i)).wide := mt (u.board.large _) e
    have q : R.ofAxis j = R.ofAxis i := u.board.alone _ y
    have l : ¬g.active j := by
      rw [active,q,ite_eq_right e]
      exact fun b => u.board.nonzero _ h (by rw [show (M (R.ofAxis i)).pin = _ from b.2]; exact u.board.narrow _ h y)
    have m : g.velocity j = 1 := by
      rw [velocity,ite_eq_right l,q,ite_eq_right (u.board.bright _ h)]
    exact ⟨j,congrArg g.pin q,m,g.trivial_vec (by rwa [q]),u.board.nonzero _ h⟩

end Sealed

end NR53.Skew.Hubs
