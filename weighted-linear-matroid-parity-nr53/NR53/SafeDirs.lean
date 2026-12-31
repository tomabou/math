import NR53.Guide

/-! Tight edges whose two prices fall are internal to the new block.
Untouched blocks have no tight edge to a falling direction. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}

namespace Guide
variable (g : Guide E)

theorem silence (u : g.active i ∨ E.dark (R.ofAxis i)) : D.c ⬝ᵥ g.vec i = 0 := by
  rcases u with a|a
  · exact E.source _ (g.member a)
  · rw [g.trivial_vec (E.inactive a),dot_axis,E.initial i a]

theorem dark (u : g.active i) (v : E.dark (R.ofAxis j)) :
    g.vec i ⬝ᵥ D.B *ᵥ g.vec j = 0 := by
  rw [D.form.skew,g.trivial_vec (E.inactive v),axis_dot,E.silent _ v _ (g.member u),neg_zero]

theorem clear (u : g.active i) (v : g.active j) (a : g.point i ≠ g.point j) :
    g.vec i ⬝ᵥ D.B *ᵥ g.vec j = 0 := by
  by_contra h
  exact a (g.group.mpr (E.collision (g.on_block _) (g.member u)
    (g.on_block _) (g.member v) h).2)

theorem possible (i : I) : g.velocity i = -1 ∨ g.velocity i = 0 ∨ g.velocity i = 1 := by
  unfold velocity
  split_ifs <;> simp

theorem falls (i : I) : g.velocity i = -1 ↔ g.active i := by
  simp only [velocity]
  split_ifs <;> simp_all

theorem waits (i : I) : g.velocity i = 0 ↔ E.dark (R.ofAxis i) := by
  by_cases a : E.dark (R.ofAxis i)
  · simp [velocity,g.still a,a]
  · simp [velocity,a]; split <;> decide

theorem lead (i : I) : g.vec i i = 1 := by
  by_cases b : i = g.point i
  · have z : g.coeff i = 0 := ite_eq_right (fun h => h.2 b)
    simp [vec,z,axis]
  · simp [vec,axis,b]

end Guide
end NR53.Skew.Hubs
