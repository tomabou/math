import LDMI.Pool

/-! Preservation of the rebuilding invariant by all three extensions
of an internal search forest. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {t T : Wood V} {x i j k h b g : V} {δ : W} {J S L X : Finset V} {U : V → Menu V}
  {q : Menu V} {lt : V → V → Bool}
set_option linter.unusedSectionVars false

namespace During
variable (a : During I r J t.guide h)
include a

theorem bundle (w : Bundle I r (.inner h) t L X b x g q lt) :
    During I (r.wrap I.f ((Site.inner h).sky r) X b x g) J
      (Function.update t.guide b q) h := by
  let s := r.wrap I.f ((Site.inner h).sky r) X b x g
  have e : s.d.below h = insert b (r.d.below h) := w.labels
  have sub : r.d.cuts \ J ⊆ s.d.cuts \ J := sdiff_subset_sdiff w.more (Subset.refl _)
  refine ⟨⟨w.ordinary,a.sub.trans w.more,?_,fun _ hk => w.seeded (a.sub hk) (a.seeds _ hk),
    ?_,a.cap⟩,a.now,?_,?_,?_⟩
  · intro k hk i hi p
    rw [w.cuts,mem_insert] at hi
    rcases hi with eq|hi
    · subst i
      have z := (w.iff_in (a.bud_live (a.sub hk))).mp p
      exact False.elim (a.bottom _ hk (w.focus.core (w.sub z)))
    exact a.up _ hk _ hi ((w.iff_old hi (a.bud_live (a.sub hk))).mp p)
  · intro i hi
    obtain ⟨m,n⟩ := mem_sdiff.mp hi
    rw [w.cuts,mem_insert] at m
    rcases m with eq|m
    · subst i; rw [Function.update_self]; exact w.ready
    have v := mem_sdiff.mpr ⟨m,n⟩
    rw [Function.update_of_ne (w.lk m)]
    exact (w.keeps m (a.off_sky a.now v)).ready (a.equip i v)
  · intro k hk mem
    exact a.bottom k hk ((w.iff_old a.cut (a.bud_live (a.sub hk))).mp mem)
  · intro k hk n
    rw [w.q (a.sub hk)]; exact a.rest k hk n
  intro k hk off
  change k ∉ s.d.below h at off
  rw [e] at off
  obtain ⟨nb,no⟩ := not_or.mp (mt mem_insert.mpr off)
  obtain ⟨p,m⟩ := Dual.mem_top.mp hk
  have old : k ∈ r.d.cuts := (mem_insert.mp (mem_sdiff.mp p).1).resolve_left nb
  rw [w.q old]
  apply a.remote _ _ no
  refine Dual.mem_top.mpr ⟨mem_sdiff.mpr ⟨old,(mem_sdiff.mp p).2⟩,?_⟩
  intro i hi g
  exact m _ (sub hi) ((w.iff_old (mem_sdiff.mp hi).1 (a.bud_live old)).mpr g)

theorem graft (w : Awake I r (.inner h) t b x) (e : r.d.Tight r.A x b) :
    During I (r.graft b x) J t.guide h := by
  have p := w.graft e
  have q := (Site.inner h).top_sub r w.top
  refine ⟨⟨p.ordinary,a.sub,a.up,fun _ hk => p.seeded (a.sub hk) (a.seeds _ hk)
    (a.local_bag q hk),?_,a.cap⟩,a.now,a.bottom,a.rest,a.remote⟩
  intro k hk
  have cut := (mem_sdiff.mp hk).1
  have n : b ∉ r.d.inside k := by
    by_cases m : k ∈ r.d.below h
    · exact (Site.mem_top.mp w.top).2 k m
    intro f
    exact disjoint_left.mp (a.toPool.disjoint a.now hk m) (r.d.under _ f)
      (Dual.mem_below.mp q).2
  exact (p.keeps cut n).ready (a.equip k hk)

theorem stage (p : Stage I (.inner h) r t R T) : During I R J T.guide h := by
  cases p with
  | wrap c _ => exact a.bundle c
  | graft c e =>
    simp only [Extension.apply,Wood.awake,Function.update_eq_self]
    exact a.graft c e
  | back c f =>
    simp only [Extension.apply,Wood.awake,Function.update_eq_self]
    exact a

theorem stages (p : Stages I (.inner h) r t R T) : During I R J T.guide h := by
  induction p with
  | refl => exact a
  | snoc _ q ih => exact (ih a).stage q

end During

theorem Stage.more (p : Stage I (.inner h) r t R T) : r.d.cuts ⊆ R.d.cuts := by
  cases p with
  | wrap c _ => exact c.more
  | graft | back => exact Subset.refl _

theorem Stages.more (p : Stages I (.inner h) r t R T) : r.d.cuts ⊆ R.d.cuts := by
  induction p with
  | refl => exact Subset.refl _
  | snoc _ q ih => exact ih.trans q.more

theorem Stage.elsewhere (p : Stage I (.inner h) r t R T) :
    R.d.cuts \ R.d.below h = r.d.cuts \ r.d.below h := by
  cases p with
  | wrap c _ => exact c.outside
  | graft | back => rfl

theorem Stages.elsewhere (p : Stages I (.inner h) r t R T) :
    R.d.cuts \ R.d.below h = r.d.cuts \ r.d.below h := by
  induction p with
  | refl => rfl
  | snoc _ q ih => exact q.elsewhere.trans ih

end LDMI
