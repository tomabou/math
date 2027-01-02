import NR53.WideLabShortCollect
import NR53.WideLabSurveyInput

/-! Support of the old merged column follows by nesting around its common pivot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder
open Finset Matrix Module Skew Wedge Wedge.Spin Nested
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {o j t : ℕ}
variable {x : Job F} {e : I ≃ Fin x.width}
  {Δ : Set I} {Z W : List I} {K A : Form F (I → F)} {π p s : I → ℤ}
  {α : Structure I} {P₀ : FamilyOut F I} {r : Bool}
  {A₀ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
open Replace
variable {y : Job F} {g : I ≃ Fin y.width} {cut len : ℕ → ℕ} {lag : Grid ℤ}
  {k b : ℕ} {a i : I}
open Replace.Partial
variable {d : ℕ}

namespace Runs
variable (h : Runs x e y g cut len lag) (u : Survey x e s π K Z)

include h u

theorem old_inside (w : k < y.count) (i : I) (t : ¬(y.archive g).zone k i) :
    (y.archive g).col k i = 0 := by
  have e' := mt (h.zone w i).mpr t
  obtain ⟨j,p⟩ := h.old _ w
  obtain ⟨j',_,q⟩ := u.point (h.top w)
  have a : j' = j := e.injective (Fin.ext (q.pivot.symm.trans (p.pin _ le_rfl)))
  subst j'
  have ne : i ≠ j := fun a => e' (a.symm ▸ q.held)
  have one : axis F i j = 0 := by simp [axis,Ne.symm ne]
  rw [p.values,Streak.merge,one,zero_add]
  refine sum_eq_zero ?_
  intro z r
  have l : z ≤ len k := Nat.le_of_lt_succ (mem_range.mp r)
  obtain ⟨j',_,q'⟩ := u.point (p.old _ l)
  have a : j' = j := e.injective (Fin.ext (q'.pivot.symm.trans (p.pin _ l)))
  subst j'
  have b := u.span.choose_spec.nested (cut k+z) _ (Nat.zero_le _)
    (Nat.add_le_add_left l _) (h.top w)
  have c := b.resolve_right (fun v => v _ q'.held q.held)
  exact sub_eq_zero.mpr ((q'.small i (fun g => e' (c _ g))).trans one.symm)

theorem grounded (v : y.shape.Low d) : Grounded y d := by
  refine ⟨h.survey_masks u,v,?_⟩
  intro k w r t
  by_cases a : r < y.width
  · obtain ⟨i,e'⟩ := g.surjective ⟨r,a⟩
    have b : (g i).val = r := congrArg Fin.val e'
    rw [← b] at t ⊢
    exact h.old_inside u w i (mt (in_mask w g i).mpr t)
  change rectangle y.count y.width _ k r = 0
  simp [rectangle,tab,w,a]

end Runs

/-! Selected coordinates and new targets are supported by the same masks. -/
section

theorem belongs (y : Job F) (lag : Grid ℤ) (k : ℕ) (w : k < y.count) :
    Covers y.shape k (Delayed.data (y.together lag) k) := by
  intro i t
  change rectangle y.count y.width y.vectors k i = 0
  by_cases a : i < y.width
  · have e : (y.flags k).2.2.2.2 i ≠ true := by
      intro v
      refine t (mem_filter.mpr ⟨mem_range.mpr a,?_⟩)
      change tab (fun _ => false) y.count (fun k => (y.flags k).2.2.2.2) k i = true
      rw [tab_in _ _ w,v]
    simp [Job.vectors,rectangle,tab,w,a,e]
  simp [rectangle,tab,w,a]

namespace Runs
variable (h : Runs x e y g cut len lag) (u : Survey x e s π K Z)
  (m : Reuses x e s Z y.count cut len)
include h u m

theorem new_inside (w : k < y.count) :
    (news (y.together lag) k).1 ∈ y.shape.area k := by
  have p : (Delayed.solve (y.together lag)).1.1 k = news (y.together lag) k :=
    ((Delayed.success (y.together lag)).1 k w).1
  obtain ⟨j,a,q⟩ := u.point (h.top w)
  have v : (x.session e).address (cut k+len k) = (e a).val := q.selected
  rw [← p,(h.survey_partitioned u m).pinAt w le_rfl,v,← h.axes]
  exact (in_mask w g a).mpr ((h.zone w _).mpr ((q.area a).mpr (q.inside _ q.live)))

theorem trusted (v : y.shape.Low d) : Trusted (y,lag) d :=
  ⟨h.grounded u v,fun _ => ⟨h.survey_masks u,v,rfl,rfl,belongs y lag,
    fun _ w => h.new_inside u m w⟩⟩

end Runs

end

end NR53.Postorder
