import NR53.InspectChoice
import NR53.UseGated

/-! A part contains at least three axes precisely when it merged or it already contained three axes. This criterion is independent of the choice of pin. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] [Fintype H] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {i j : Fin n} {y : Drive F}
namespace Inspection
variable (w : Inspection R y) {a : w.guide.Heads} {k : H}
include w

omit w in
theorem third_axis (h : R.Broad k) (v : Fin n) :
    ∃ i j, R.ofAxis i = k ∧ R.ofAxis j = k ∧ i ≠ v ∧ j ≠ v ∧ i ≠ j := by
  obtain ⟨i,j,a,b,d,e,r⟩ := h.two
  by_cases l : i = v
  · subst v
    exact ⟨R.hub k,j,R.own _,b,d.symm,r.symm,e.symm⟩
  by_cases m : j = v
  · subst v
    exact ⟨i,R.hub k,a,R.own _,r,e.symm,d⟩
  exact ⟨i,j,a,b,l,m,r⟩

theorem carry_large (e : k ∈ w.block a) (h : R.Broad k) : w.parts.Broad a := by
  obtain ⟨i,j,f,g,d,v,r⟩ := third_axis h a.val
  exact ⟨i,j,w.joins.mpr (by rw [f];exact e),w.joins.mpr (by rw [g];exact e),d,v,r⟩

theorem single_large (e : ∀ k ∈ w.block a, k = R.ofAxis a.val) (h : w.parts.Broad a) :
    R.Broad (R.ofAxis a.val) := by
  obtain ⟨i,j,f,g,d,v,r⟩ := third_axis h (R.hub (R.ofAxis a.val))
  exact ⟨i,j,e _ (w.joins.mp f),e _ (w.joins.mp g),d,v,r⟩

theorem lone (h : ¬w.parts.Broad a) (e : k ∈ w.block a) : k = R.ofAxis a.val :=
  Guide.alone h k e

theorem split_heads :
    w.parts.Broad a ↔ R.Broad (R.ofAxis a.val) ∨ ∃ k ∈ w.block a, k ≠ R.ofAxis a.val := by
  constructor
  · intro h
    by_cases d : ∃ k ∈ w.block a, k ≠ R.ofAxis a.val
    · exact .inr d
    exact .inl (w.single_large (fun k v => by_contra (fun u => d ⟨k,v,u⟩)) h)
  rintro (t|⟨k,r,e⟩)
  · exact w.carry_large (w.self _) t
  exact by_contra fun h => e (w.lone h r)

theorem owner_iff : w.guide.boss k = a ↔ k ∈ w.block a :=
  w.guide.boss_iff _ _

end Inspection

end NR53.Front
