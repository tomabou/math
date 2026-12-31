import NR53.Grouping
import NR53.Side

/-! One distinguished coordinate for every full block of the static
decomposition. Directions are represented in the *old* coordinates.
A locked block travels in its original pivot direction only. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H}

structure Guide (E : R.Resolution) where
  pin : H → I
  group : ∀ {k l}, pin k = pin l ↔ E.together k l
  atPin : ∀ {k}, E.full k → E.row k (pin k) ≠ 0

namespace Sealed
variable [Fintype H] (s : Sealed E M L)

def guide (s : Sealed E M L) (v : E.Visible) : Guide E where
  pin k := (M k).pin
  group := s.same_pin v
  atPin := by
    intro k e
    have m := s.board.touched _ ((s.status v).mpr e)
    obtain ⟨_,_,h⟩ := s.scale m e
    exact fun n => s.line_pin m (by rw [h,Pi.smul_apply,n,smul_zero])

end Sealed

namespace Guide
variable (g : Guide E)

def point (i : I) := g.pin (R.ofAxis i)
def active (i : I) :=
  if E.full (R.ofAxis i) then i ≠ g.point i
  else ¬E.dark (R.ofAxis i) ∧ i = R.hub (R.ofAxis i)

def coeff (i : I) :=
  if E.full (R.ofAxis i) ∧ i ≠ g.point i then E.row (R.ofAxis i) i /
    E.row (R.ofAxis i) (g.point i) else 0

def vec (i : I) := axis F i - g.coeff i • axis F (g.point i)
def velocity (i : I) : ℤ := if g.active i then -1 else if E.dark (R.ofAxis i) then 0 else 1

theorem still (a : E.dark (R.ofAxis i)) : ¬g.active i := by
  simp [active,E.inactive a,a]

theorem trivial_vec (a : ¬E.full (R.ofAxis i)) : g.vec i = axis F i := by
  simp [vec,coeff,a]

theorem on_block (i : I) : E.onPart (R.ofAxis i) (g.vec i) := by
  intro j n
  have a : j ≠ i := by rintro rfl; exact n (E.eqv.refl _)
  by_cases u : E.full (R.ofAxis i)
  · have d : j ≠ g.point i := by rintro rfl; exact n (E.atom (g.atPin u))
    simp [vec,axis,a,d]
  · simp [g.trivial_vec u,axis,a]

theorem member (h : g.active i) : g.vec i ∈ R.W univ D.c := by
  unfold active at h
  split at h
  next e =>
    apply E.in_space e (g.on_block i)
    rw [vec,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul,coeff,
      ite_eq_left (And.intro e h),div_mul_cancel₀ _ (show E.row (R.ofAxis i) (g.point i) ≠ 0 from g.atPin e),sub_self]
  next e =>
    rw [g.trivial_vec e,congrArg (axis F) h.2]
    exact E.pivot_member e h.1

theorem parallel {C : Type} {γ : I → C} {σ : C → C} {q : C}
    (a : Graded D.B γ σ) (b : Function.Involutive σ)
    (c : MonoRow γ q D.c) (i : I) : MonoRow γ (γ i) (g.vec i) := by
  intro j u
  by_cases d : j = i
  · exact congrArg γ d
  by_cases m : j = g.point i
  · have v : g.coeff i ≠ 0 := by
      intro e
      exact u (by simp [vec,e,axis,d])
    unfold coeff at v
    split at v
    next p =>
      rw [m]
      exact E.one_grade a b c p.1 (g.atPin p.1)
        (fun z => v (by rw [z,zero_div]))
    · exact (v rfl).elim
  · exact False.elim (u (by simp [vec,axis,d,m]))

end Guide
end NR53.Skew.Hubs
