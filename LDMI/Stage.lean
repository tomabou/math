import LDMI.Enlarge
import LDMI.Awake

/-! The three changes of a forest. The active set grows strictly even
at a merge, since at least one of the distinct selected inlets is kept.
No numeric potential involving weights is required for one search. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {z : Site V} {x y i j k h a b u v g : V} {t T : Wood V}
  {J P U : Finset V} {m : Menu V} {lt : V → V → Bool}
set_option linter.unusedSectionVars false

inductive Stage (I : Problem V K W) (z : Site V) :
    State V K W → Wood V → State V K W → Wood V → Prop
  | wrap {r : State V K W} {t : Wood V} {J U : Finset V} {b x g : V}
      {m : Menu V} {lt : V → V → Bool}
      (c : Bundle I r z t J U b x g m lt) (extra : ∃ i ∈ m.keys, i ∉ t.active) :
      Stage I z r t (r.wrap I.f (z.sky r) U b x g)
        ((Extension.front J b x m lt).apply t (r.wrap I.f (z.sky r) U b x g).d)
  | graft {r : State V K W} {t : Wood V} {b x : V}
      (c : Awake I r z t b x) (e : r.d.Tight r.A x b) :
      Stage I z r t (r.graft b x) ((t.awake b x b false).apply t r.d)
  | back {r : State V K W} {t : Wood V} {b x g : V}
      (c : Awake I r z t b x) (f : Forest I r z ((t.awake b x g true).apply t r.d)) :
      Stage I z r t r ((t.awake b x g true).apply t r.d)

theorem Sprout.stage (p : Sprout I r z t b x g) :
    Stage I z r t (r.wrap I.f (z.sky r) {g,I.f.mate g} b x g)
      ((t.sprout I.f b x g).apply t (r.wrap I.f (z.sky r) {g,I.f.mate g} b x g).d) :=
  .wrap p.bundle ⟨I.f.mate g,mem_singleton_self _,
    disjoint_right.mp p.idle (by simp)⟩

theorem Gather.extra (c : Gather I r z t J a b) : ∃ i ∈ t.newKeys J a, i ∉ t.active := by
  obtain ⟨k,hk,n⟩ : ∃ k ∈ J, k ≠ a := by
    by_contra! g
    exact c.many.not_ge (card_le_one.mpr (fun i hi j hj => (g i hi).trans (g j hj).symm))
  have e := (c.tree.parent _ (c.sub hk)).entry
  have v := c.inlet hk e
  have ne : t.ent k ≠ t.ent a := by
    intro h
    exact n ((c.tree.own_inlet (c.sub hk) e).symm.trans
      ((congrArg t.own h).trans (c.tree.own_inlet (c.sub c.head) c.entry)))
  exact ⟨_,mem_erase.mpr ⟨ne,mem_union_right _ v⟩,c.idle v⟩

namespace Stage
variable (p : Stage I z r t R T)
include p

theorem after : Forest I R z T := by
  cases p with
  | wrap c _ => exact c.done
  | graft c e => exact c.front e
  | back _ f => exact f

theorem active : t.active ⊂ T.active := by
  cases p with
  | wrap _ extra =>
    obtain ⟨i,hi,n⟩ := extra
    exact ⟨subset_union_left,fun h => n (h (mem_union_right _ hi))⟩
  | @graft b x c _ =>
    obtain ⟨i,hi⟩ := c.menu.real
    have m : i ∈ (t.awake b x b false).output.keys := (mem_inter.mp hi).1
    exact ⟨subset_union_left,fun h => c.dis m (h (mem_union_right _ m))⟩
  | @back b x g c _ =>
    have m : b ∈ (t.awake b x g true).output.keys := mem_singleton_self _
    exact ⟨subset_union_left,fun h => c.dis m (h (mem_union_right _ m))⟩

theorem progress : t.active.card < T.active.card := card_lt_card p.active
theorem labels : z.labels r ⊆ z.labels R := by
  cases p with
  | wrap c _ => rw [c.labels]; exact subset_insert ..
  | graft => cases z <;> exact Subset.refl _
  | back => exact Subset.refl _

theorem stays (hk : k ∈ z.labels r) : R.d.inside k = r.d.inside k := by
  cases p with
  | wrap c _ => exact (c.still hk).inside
  | graft | back => rfl

theorem real_mark (hi : i ∈ I.f.real) (g : Marked I r z i) : Marked I R z i := by
  obtain ⟨s,G,h⟩ := g
  cases p with
  | wrap c _ => exact ⟨s,G,c.enlarge.extend h⟩
  | @graft b _ c e =>
    exact ⟨s,G,h.graft (c.graft e) (z.top_sub r c.top)
      (fun he => c.forest.lam.not_real c.cut (he ▸ hi))⟩
  | back => exact ⟨s,G,h⟩

theorem running (h : z.running r) : z.running R := by
  cases p with
  | wrap c _ =>
    cases z with
    | all => exact h
    | inner k =>
      have u0 : k ∈ r.d.cuts := c.opened
      change 0 < (r.wrap _ _ _ _ _ _).d.q k
      rw [c.q u0]; exact h
  | graft => cases z <;> exact h
  | back => exact h

theorem req : R.S = r.S := by cases p <;> rfl

end Stage

inductive Stages (I : Problem V K W) (z : Site V) :
    State V K W → Wood V → State V K W → Wood V → Prop
  | refl {r : State V K W} {t : Wood V} (f : Forest I r z t) : Stages I z r t r t
  | snoc {r R S : State V K W} {t T H : Wood V}
      (start : Stages I z r t R T) (step : Stage I z R T S H) : Stages I z r t S H

namespace Stages
variable (p : Stages I z r t R T)
include p

theorem after : Forest I R z T := by cases p with
  | refl f => exact f
  | snoc _ q => exact q.after
theorem labels : z.labels r ⊆ z.labels R := by induction p with
  | refl => exact Subset.refl _
  | snoc _ q ih => exact ih.trans q.labels
theorem stays (hk : k ∈ z.labels r) : R.d.inside k = r.d.inside k := by induction p with
  | refl => rfl
  | snoc p q ih => exact (q.stays (p.labels hk)).trans ih
theorem real_mark (hi : i ∈ I.f.real) (g : Marked I r z i) : Marked I R z i := by
  induction p with
  | refl => exact g
  | snoc _ q ih => exact q.real_mark hi ih
theorem running (h : z.running r) : z.running R := by induction p with
  | refl => exact h
  | snoc _ q ih => exact q.running ih
theorem req : R.S = r.S := by induction p with
  | refl => rfl
  | snoc _ q ih => exact q.req.trans ih

end Stages
end LDMI
