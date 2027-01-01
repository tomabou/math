import FastLDMI.Scan.Facts
import FastLDMI.Star.Lift

/-!
# The true model exists over any input field

It is used only to show that the confirmed columns are sound and that
a merge can be made locally, using just the two parent times.
-/

open LDMI Matrix
open scoped Matrix Classical
namespace FastLDMI.Star.System
variable {V F : Type} [Fintype V] [DecidableEq V] [Field F]
  {i : V} {S : System V F} {r v : V → F}

theorem other_row (b : Blocks S) (d : Parameters S)
    (hot : S.Hot i) (ext : ∀ x, S.Reach x → S.pr i x = x → r ⬝ᵥ x = 0)
    (nz : r i ≠ 0) (inc : S.pr i v = v) :
    S.Reach v ↔ r ⬝ᵥ v = 0 := by
  refine ⟨fun h => ext _ h inc,fun z => ?_⟩
  let x := (b.normal ⬝ᵥ v) • unitVec F i - b.normal i • v
  have e : S.pr i x = x := by
    unfold x; rw [pr_sub,pr_smul,pr_smul,inc,pr_unit (S.near_refl i)]
  have g : S.Reach x := by
    rw [b.hyper d hot e]
    unfold x
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dot_unit,smul_eq_mul,
      smul_eq_mul,mul_comm,sub_self]
  have t := ext _ g e
  unfold x at t
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dot_unit,z,smul_zero,sub_zero,
    smul_eq_mul] at t
  exact (b.hyper d hot inc).mpr ((mul_eq_zero.mp t).resolve_right nz)

end FastLDMI.Star.System

namespace FastLDMI.Scan.Proper
open Star Star.Generic

noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {i : V} {u r : V → K} (h : Proper D)

abbrev system := build h.fix h.alt D.c
abbrev deriv := parameters h.fix h.alt D.c
abbrev inv := blocks h.fix h.alt D.c

def model : Model D := ⟨h.system.Near,h.system.Hot,fun v => h.system.Reach (vec v)⟩

theorem project (inc : h.model.Within i u) : h.system.pr i (vec u) = vec u := by
  ext j
  by_cases e : h.system.Near i j
  · exact e.pr_eq _
  · have z : u j = 0 := by by_contra g; exact e (inc j g)
    rw [System.pr_out e,vec,z,map_zero]

theorem outside (ext : h.model.External i r) : vec r = h.system.c ∨
    ∃ v, h.system.Reach v ∧ h.system.pr i v = 0 ∧ vec r = h.system.B *ᵥ v := by
  rcases ext with rfl | ⟨v,hv,g,rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨vec v,hv,?_,vec_mul D.B v⟩
    rw [← h.system.pr_zero i]
    exact System.pr_congr fun j e => by rw [vec,g j e,map_zero]; rfl

theorem disappears (ext : h.model.External i r) {j : V} (zero : h.system.y j = 0) :
    r j = 0 := by
  apply (at_zero (V := V) _).mp
  change vec r j = 0
  rcases h.outside ext with q | ⟨v,hv,_,q⟩
  · have t := (System.Reach.output h.inv h.deriv).passive h.deriv zero
    rw [System.y_vec,Pi.add_apply,t,add_zero] at zero
    rw [q,zero]
  · rw [q,hv.passive h.deriv zero]

theorem facts : h.model.Facts := by
  refine ⟨h,fun g => System.Near.symm g,fun g j => System.Near.trans g j,
    fun e => System.Near.star e,fun g => (System.Near.hot g h.deriv).mp,
    fun g => System.Near.cold_eq g h.deriv,?_,?_,?_⟩
  · intro i r cold ext
    exact h.disappears ext (j := D.hub i) (not_ne_iff.mp cold)
  · intro i r cold ext touch
    have nz : h.system.y i ≠ 0 := fun e => touch (h.disappears ext e)
    change h.system.Reach (vec (unitVec K (D.hub i)))
    rw [vec_unit]
    exact h.inv.hub_reached h.deriv cold nz
  · intro i r v hot ext touch inc
    have a : ∀ x, h.system.Reach x → h.system.pr i x = x → vec r ⬝ᵥ x = 0 := by
      intro x hx ix
      rcases h.outside ext with q | ⟨u,g,out,q⟩
      · rw [q,hx.annihilate]
      · rw [q,dotProduct_comm,hx.cross g h.inv h.deriv ix out]
    have n : vec r i ≠ 0 := fun e => touch ((at_zero (V := V) _).mp e)
    change h.system.Reach (vec v) ↔ _
    rw [System.other_row h.inv h.deriv hot a n (h.project inc),vec_dot,at_zero]

theorem detect (g : h.model.good u) (nz : r ⬝ᵥ u ≠ 0) : Pass D.hub D.B D.c r := by
  rw [witness h.fix h.alt]
  exact ⟨vec u,g,by rw [vec_dot,ne_eq,at_zero]; exact nz⟩

end
end FastLDMI.Scan.Proper
