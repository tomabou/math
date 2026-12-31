import NR53.CrossForm
import NR53.OpenMix
import NR53.ProjectExternal

/-! At a passive destination, a tight entry at the end of a positive interval must come from a falling source and was tight throughout the interval. -/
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

section

def Guide.Passive (g : Guide E) (y : I → F) :=
  ∀ j, y j ≠ 0 → g.velocity j = 1

theorem Guide.passive_ax (a : g.velocity i = 1) : g.Passive (axis F i) := by
  intro j m
  by_cases h : j = i
  · exact h ▸ a
  exact (m (by simp [axis,h])).elim

theorem Guide.Passive.zero (w : g.Passive y) : restrictAxes g.active y = 0 := by
  ext i
  by_cases h : y i = 0
  · simp [restrictAxes,h]
  have t : ¬g.active i := fun a => by have := (g.falls i).mpr a;have := w i h;omega
  simp [restrictAxes,t]

namespace EndTime
variable (h : EndTime g S B c p u t)
include h

theorem old_edge (a : g.velocity j = 1) (i : I) :
    C.B i j = if g.active i then g.outside D.B i j else 0 := by
  by_cases v : g.active i
  · rw [ite_eq_left v,h.edge,(g.falls _).mpr v,a,Guide.outside,of_apply,
      (h.scene.adapted g i j).2]
    simp only [neg_add_cancel,mul_zero,add_zero]
    split_ifs <;> tauto
  rw [ite_eq_right v]
  by_contra m
  have b := h.slope m
  have l := mt (g.falls i).mp v
  have k := g.possible i
  omega

theorem old_input (a : g.velocity j = 1) : C.c j = g.pullRow D.c j := by
  rw [h.base,a,Guide.pullRow,(h.scene.scalar g j).2]
  simp

theorem old_pair (a : g.Passive y) (x : I → F) :
    x ⬝ᵥ C.B *ᵥ y = restrictAxes g.active x ⬝ᵥ g.outside D.B *ᵥ y := by
  apply sum_congr rfl
  intro i _
  have d : (C.B *ᵥ y) i = if g.active i then (g.outside D.B *ᵥ y) i else 0 := by
    change C.B i ⬝ᵥ y = if g.active i then g.outside D.B i ⬝ᵥ y else 0
    by_cases b : g.active i
    · rw [ite_eq_left b]
      apply sum_congr rfl
      intro j _
      by_cases e : y j = 0
      · simp [e]
      rw [h.old_edge (a j e),ite_eq_left b]
    rw [ite_eq_right b]
    apply sum_eq_zero
    intro j _
    by_cases e : y j = 0
    · simp [e]
    rw [h.old_edge (a j e),ite_eq_right b,zero_mul]
  rw [d]
  simp only [restrictAxes,LinearMap.coe_mk,AddHom.coe_mk]
  split <;> simp [*]

theorem old_row (a : g.Passive y) :
    C.c ⬝ᵥ y = g.pullRow D.c ⬝ᵥ y := by
  apply sum_congr rfl
  intro j _
  by_cases e : y j = 0
  · simp [e]
  rw [h.old_input (a j e)]

end EndTime

end

/-! P.21.1. The same projection works for every old rank and arbitrary linear combinations, also when both sides were simultaneously opened. -/
section

def Guide.projected (g : Guide E) (q : Opening Y S) :=
  (restrictAxes (F:=F) g.active).comp q.lift

namespace EndTime
variable (h : EndTime g S B c p u t) {q : Opening Y S}
include h

theorem projected_pair (e : Apart S.ofAxis x y) (b : g.Passive (q.lift y)) :
    x ⬝ᵥ T.B *ᵥ y = g.projected q x ⬝ᵥ g.outside D.B *ᵥ q.lift y :=
  (exterior q e).trans (h.old_pair b _)

theorem projected_source (e : q.adj C.c = T.c) (b : g.Passive (q.lift y)) :
    T.c ⬝ᵥ y = g.pullRow D.c ⬝ᵥ q.lift y := by
  have l := LinearMap.congr_fun (q.dual C.c) y
  rw [LinearMap.comp_apply,dotProductEquiv_apply_apply,dotProductEquiv_apply_apply,e] at l
  exact l.symm.trans (h.old_row b)

end EndTime

end

/-! A nonzero response coordinate that is not a final active location must be the pivot of a hyperplane. One of the other coordinates is active in that very group. -/
namespace Guide
variable (g : Guide E)

theorem extra (r : z ∈ R.W univ D.c) (s : z i ≠ 0) (v : ¬g.active i) :
    E.full (R.ofAxis i) ∧ g.point i = i ∧ ∃ j, j ≠ i ∧ z j ≠ 0 ∧
      E.full (R.ofAxis j) ∧ g.active j ∧ g.point j = i := by
  have l := (E.span z).mp r
  have h : E.full (R.ofAxis i) := by
    by_contra n
    rw [active,ite_eq_right n] at v
    exact s (l.2 i n (by tauto))
  rw [active,ite_eq_left h] at v
  have a : g.point i = i := (not_ne_iff.mp v).symm
  refine ⟨h,a,?_⟩
  by_contra q
  have d := l.1 _ h
  unfold dotProduct at d
  rw [sum_eq_single i] at d
  · have m : E.row (R.ofAxis i) i ≠ 0 := by
      have t : E.row (R.ofAxis i) (g.point i) ≠ 0 := g.atPin h
      rwa [a] at t
    exact mul_ne_zero m s d
  · intro j _ v
    by_cases b : E.row (R.ofAxis i) j = 0
    · exact mul_eq_zero_of_left b _
    by_cases y : z j = 0
    · exact mul_eq_zero_of_right _ y
    have e := E.atom b
    have p : g.point j = i := (g.group.mpr (E.eqv.symm e)).trans a
    have f := (E.same e).mp h
    exact False.elim (q ⟨j,v,y,f,by rw [active,ite_eq_left f,p];exact v,p⟩)
  · simp

end Guide

end NR53.Skew.Hubs
