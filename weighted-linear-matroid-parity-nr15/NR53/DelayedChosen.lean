import NR53.DelayedRanked

/-! The final representative of a full group has exactly the original entrance time, even after pivot selection. For a narrow group keep the original passive pivot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x : I → F}
namespace Delayed
variable {A : Set I} {T S : Finset U} {μ : H → H} {q : I → F}

variable {σ : I → ℕ} {m n t : ℕ} {y : I → F} {a : H}

variable {P : I → Prop} {N : Table F H I} {G : Posted F I} {τ : I → ℕ}
  {B : Set I}

def Chosen (_g : Guide E) (M : Table F H I) (i : I) :=
  E.full (R.ofAxis i) ∨ (M (R.ofAxis i)).pin = i

theorem passive_data {g : Guide E} (v : g.velocity i = 1) :
    ¬g.active i ∧ ¬E.dark (R.ofAxis i) ∧
    (E.full (R.ofAxis i) → g.point i = i) ∧ g.vec i = axis F i := by
  have a : ¬g.active i := fun e => by have := (g.falls i).mpr e; omega
  have b : ¬E.dark (R.ofAxis i) := fun e => by have := (g.waits i).mpr e;omega
  have d (e : E.full (R.ofAxis i)) : g.point i = i := by
    by_contra h
    exact a (by rw [Guide.active,ite_eq_left e]; exact Ne.symm h)
  refine ⟨a,b,d,?_⟩
  by_cases e : E.full (R.ofAxis i)
  · simp [Guide.vec,Guide.coeff,d e]
  exact g.trivial_vec e

namespace Closed
variable [Fintype H] (s : Closed E M L σ)
include s
open Guide EndTime
variable (g : Guide E) {id : I → ℕ}
include g

omit g in
theorem early_outer (p : (M k).live) (a : Notice D L σ t x) (e : t < (M k).time) :
    Outer E L σ k t x := by
  by_contra u
  obtain ⟨i,r,h,_,w⟩ := inner_of a u
  have d := s.early _ r
  rw [← (s.merged_live p (s.permits _ r).1).mpr w,h] at d
  omega

omit g in
theorem old_min (p : (M k).live) (a : E.full k) (b : E.row k i ≠ 0)
    (c : Notice D L σ t x) (d : x i ≠ 0) : (M k).time ≤ t := by
  by_contra! e
  obtain ⟨f,u,h⟩ := s.outer_line a (s.early_outer p c e) (E.atom b) d
  obtain ⟨l,r,q⟩ := s.scale p a
  have v : E.row k (M k).pin ≠ 0 := fun w => s.line_pin p
    (by rw [q,Pi.smul_apply,smul_eq_mul,w,mul_zero])
  exact (mul_ne_zero u v) ((h _ (s.refines k)).symm.trans (s.before p c e))

theorem chosen_first (e : g.velocity i = 1) (p : (M (R.ofAxis i)).live) (c : Chosen g M i) :
    First D L σ i (M (R.ofAxis i)).time (M (R.ofAxis i)).entry := by
  rcases c with f|b
  · have a := g.atPin f
    change E.row (R.ofAxis i) (g.point i) ≠ 0 at a
    rw [(passive_data e).2.2.1 f] at a
    obtain ⟨l,r,q⟩ := s.shade_scale p f
    have u := q i (E.eqv.refl _)
    rw [Frame.at_entry p rfl] at u
    exact ⟨(s.parent _ p).issued,by rw [u];exact mul_ne_zero r a,fun _ _ => s.old_min p f a⟩
  have y := s.parent _ p
  rw [b] at y
  exact y

end Closed
end Delayed
end NR53.Skew.Hubs
