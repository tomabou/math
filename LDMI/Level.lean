import LDMI.Potential

/-! At equal potential the new search only visits already existing
top flowers. Grafts at distinct flowers account for all matrix edits. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {z : Site V} {x y i j k h a b u v g : V} {t T : Wood V}
  {A B : Stop I z} {P : Finset V}
set_option linter.unusedSectionVars false

inductive Edits (I : Problem V K W) (r : State V K W) : Mat V K → Finset V → Prop
  | start : Edits I r r.A ∅
  | step {M : Mat V K} {P : Finset V} {b x : V} (prev : Edits I r M P)
      (new : b ∉ P) (g : Graft I {r with A := M} b x) :
      Edits I r (({r with A := M} : State V K W).graft b x).A (insert b P)

def Cleared (r : State V K W) (t : Wood V) :=
  ∀ k ∈ t.fwd, ∀ i ∈ r.d.inside k, r.A (t.par k) i = 0

theorem Awake.front_clear (c : Awake I r z t b x) (e : r.d.Tight r.A x b) (p : Cleared r t) :
    Cleared (r.graft b x) ((t.awake b x b false).apply t r.d) := by
  intro k hk i hi
  by_cases n : k = b
  · subst k
    change (r.graft b x).A (((t.awake b x b false).apply t r.d).par (t.awake b x b false).bud) _ = _
    rw [Extension.par]; exact (c.graft e).kill hi
  rw [(t.awake b x b false).old_fwd n (notMem_empty _)] at hk
  have s := (Wood.mem_fwd.mp hk).1
  have ap := c.forest.toFocus.top_disj c.top (c.forest.seen s) (Ne.symm n)
  have ne : i ∉ r.d.inside b := fun h => disjoint_left.mp ap (r.d.under _ h) (r.d.under _ hi)
  have pa := (c.forest.parent _ s).act
  have np : t.par k ∉ r.d.inside b := fun m => disjoint_left.mp c.idle (r.d.under _ m) pa
  have eq : ((t.awake b x b false).apply t r.d).par k = t.par k := Function.update_of_ne n ..
  rw [eq,(c.graft e).outer np ne]; exact p _ hk _ hi

theorem Awake.back_clear (c : Awake I r z t b x) (p : Cleared r t) (g : V) :
    Cleared r ((t.awake b x g true).apply t r.d) := by
  intro k hk i hi
  have n : k ≠ b := by
    rintro rfl
    exact (Wood.mem_fwd.mp hk).2 (by simp [Wood.awake,Extension.apply])
  have eq : ((t.awake b x g true).apply t r.d).par k = t.par k := Function.update_of_ne n ..
  rw [eq]
  exact p k (((t.awake b x g true).old_fwd n (notMem_empty _)).mp hk) i hi

structure Level (I : Problem V K W) (r : State V K W) (t : Wood V)
    (R : State V K W) (T : Wood V) : Prop where
  same : R = {r with A := R.A}
  guide : T.guide = t.guide
  clear : Cleared R T
  edits : Edits I r R.A T.fwd

theorem Stages.level (p : Stages I z r t R T) (start : t.seen = ∅)
    (e : z.labels R = z.labels r) : Level I r t R T := by
  induction p with
  | @refl t _ =>
    have h : t.fwd = ∅ := by simp [Wood.fwd,start]
    exact ⟨rfl,rfl,by unfold Cleared; rw [h]; simp,by rw [h]; exact Edits.start⟩
  | snoc p q ih =>
    have m := Subset.antisymm (q.labels.trans e.subset) p.labels
    have prev := ih start m
    cases q with
    | @wrap J U b x g m0 lt c _ =>
      have n := c.fresh
      have hn := c.maximal
      have h := (e.trans m.symm).subset (Site.mem_top.mp hn).1
      exact False.elim (n (z.label_sub _ h))
    | @graft b x c g =>
      have h : b ∉ _ := c.fresh
      have uc := c.front_clear g prev.clear
      refine ⟨?_,?_,uc,?_⟩
      · rw [prev.same]; rfl
      · simpa only [Extension.apply,Wood.awake,Function.update_eq_self] using prev.guide
      · have n := c.no
        have step := Edits.step prev.edits (fun f => h (Wood.mem_fwd.mp f).1)
          (x := x) (by rw [← prev.same]; exact c.graft g)
        rw [← prev.same] at step
        have hv := c.forest.rev
        convert step using 1
        ext i
        simp only [Wood.mem_fwd,Extension.apply,Wood.awake,Bool.false_eq_true,if_false,
          sdiff_empty,mem_insert]
        grind
    | @back b x g c _ =>
      refine ⟨prev.same,?_,c.back_clear prev.clear g,?_⟩
      · simpa only [Extension.apply,Wood.awake,Function.update_eq_self] using prev.guide
      convert prev.edits using 1
      ext i
      have n := c.fresh
      simp only [Wood.mem_fwd,Extension.apply,Wood.awake,if_true,sdiff_empty,mem_insert]
      grind

end LDMI
