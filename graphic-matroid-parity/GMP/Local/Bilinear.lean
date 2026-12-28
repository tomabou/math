import GMP.Local.Standing

/-!
# The whole bilinear form on signals annihilating the tip rows
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

variable (run : Change.Lineage G.matrix s t h.code)

theorem difference_live (live : h.Carrier E) : h.Carrier (E - h.extendMajor run E) := by
  intro x nz
  by_cases ne : E x = 0
  · exact h.extend_live run E x (fun off => nz (by simp [ne,off]))
  exact live _ ne

theorem difference_killed (kill : h.Killed E) : h.Killed (E - h.extendMajor run E) := by
  intro e me
  have off : face t (h.extendMajor run E) e.1 = 0 := by
    rw [h.extend_reply,Matrix.mulVec,dotProduct]
    exact sum_eq_zero (fun y _ => mul_eq_zero_of_left (h.K0_minor (h.minor_tip me) y) _)
  simp only [face,Pi.sub_apply,mul_sub,sum_sub_distrib]
  exact sub_eq_zero.mpr ((kill e me).trans off.symm)

theorem difference_major (E : SignalSpace n m) : h.majorPart (E - h.extendMajor run E) = 0 := by
  funext x
  rw [majorPart]
  split
  next ok => exact sub_eq_zero.mpr (h.extend_cell run E ok).symm
  rfl

include run in
theorem bilinear (left : h.Carrier C) (l : h.Killed C) (right : h.Carrier E) (r : h.Killed E) :
    (∑ x, C x * face t E x) = h.coefficients C ⬝ᵥ (h.K0 *ᵥ h.coefficients E) := by
  have zero := h.quiet_sum (h.difference_live run right) (h.difference_killed run r)
    (h.difference_major run E) l
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib] at zero
  rw [Harmonic.symmetric,sub_eq_zero.mp zero,Harmonic.symmetric]
  have eq (v : SignalSpace n m) (act : h.Carrier v) (live : h.Killed v) :
      h.coefficients v = h.majorPart v := funext (h.concentrate run act live)
  rw [eq C left l,eq E right r,dotProduct]
  apply sum_congr rfl
  intro x _
  rw [h.extend_reply run]
  by_cases valid : h.major x
  · rw [show h.majorPart C x = C x from ite_eq_left valid]
  have z : (h.K0 *ᵥ h.majorPart E) x = 0 :=
    sum_eq_zero (fun y _ => mul_eq_zero_of_left (h.K0_minor valid y) _)
  rw [z,mul_zero,mul_zero]

end GMP.Panels.FrozenChart
