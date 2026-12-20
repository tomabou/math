import LDMI.Cultivate

/-! A witness of each real pair forces every exposed cut to be
forward at an internal stop. This also identifies its potential. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {t : Wood V} {x i j k h b : V} {δ : W}
set_option linter.unusedSectionVars false

theorem Seeded.covers (a : Seeded I r h) (f : Forest I r (.inner h) t)
    (w : Width I r (.inner h) t δ) (hk : k ∈ (Site.inner h).top r) : k ∈ t.fwd := by
  have q := (Site.inner h).top_cut r hk
  obtain ⟨i,hi⟩ := f.lam.hit k q
  obtain ⟨x,hx,e⟩ := a _ (f.local_real ((Site.inner h).top_sub _ hk) hi)
  have g : x ∈ r.d.reals I.f k := by
    rcases mem_insert.mp hx with h|h
    · rwa [h]
    rw [mem_singleton.mp h]; exact (f.lam.paired_reals q).mem hi
  exact f.outlet_body hk (Dual.mem_reals.mp g).2 (e.move f w).1

theorem Seeded.move (a : Seeded I r h) (f : Forest I r (.inner h) t)
    (w : Width I r (.inner h) t δ) : Seeded I (r.move (.inner h) t δ) h := by
  intro i hi
  obtain ⟨x,hx,e⟩ := a i hi
  exact ⟨x,hx,(e.move f w).2⟩

theorem Stop.covered (D : Stop I (.inner h)) (a : Seeded I D.r h) :
    D.potential = ((D.r.d.below h).card : ℤ) := by
  have e : ∀ k ∈ (Site.inner h).labels D.r, D.score k = 1 := by
    intro k hk
    obtain ⟨j,hj,p⟩ := D.halt.lam.covered ((Site.inner h).label_sub _) hk
    exact D.best ⟨j,a.covers D.halt.toForest D.w hj,p (D.r.d.center k)⟩
  rw [Stop.potential,sum_congr rfl e,Site.labels_inner]
  simp

namespace Forest
variable (f : Forest I r (.inner h) t)
include f
local notation "s" => r.move (Site.inner h) t δ

theorem parent_cut : h ∈ r.d.cuts := f.opened

theorem seen_below : t.seen ⊆ r.d.below h := fun _ => f.label

theorem rate_ancestor (hk : k ∈ r.d.cuts) (p : h ∈ r.d.inside k)
    (i : V) :
    (s).d.rate (r.d.below k) i = r.d.rate (r.d.below k) i +
      (t.drift r.d δ i + if i ∈ r.d.inside h then δ else 0) := by
  have sub : t.seen ⊆ r.d.below k := by
    intro j hj
    exact Dual.mem_below.mpr ⟨f.cut hj,f.lam.trans hk f.parent_cut p
      (Dual.mem_below.mp (f.seen_below hj)).2⟩
  have eh := Dual.mem_below.mpr ⟨f.parent_cut,p⟩
  let pen (j : V) := if h = j then (if i ∈ r.d.inside j then δ else 0) else 0
  have extra : ∑ j ∈ r.d.below k, pen j = if i ∈ r.d.inside h then δ else 0 := by
    simp [pen,eh]
  have shift : (∑ j ∈ r.d.below k, if i ∈ r.d.inside j then (s).d.q j else 0) =
      (∑ j ∈ r.d.below k, if i ∈ r.d.inside j then r.d.q j else 0) +
        t.due r.d δ i - if i ∈ r.d.inside h then δ else 0 := by
    rw [← f.due_eq (r.d.below_sub k) sub,← extra,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases e : i ∈ r.d.inside j <;> by_cases b : h = j <;>
      simp only [State.move,pen,Site.inner.injEq,e,b,ite_true,ite_false] <;> ring
  simp only [Dual.rate,show (s).d.inside = r.d.inside from rfl,shift]
  change r.d.a i + t.deltaA δ i - _ = _
  rw [← f.drift_eq]; ring

theorem rate_nondecreasing (hk : k ∈ r.d.cuts) (p : h ∈ r.d.inside k)
    (hd : 0 ≤ δ) (i : V) :
    r.d.rate (r.d.below k) i ≤ (s).d.rate (r.d.below k) i := by
  rw [f.rate_ancestor hk p]
  by_cases m : i ∈ r.d.inside h
  · rw [if_pos m,Wood.drift]
    split_ifs <;> linarith
  rw [if_neg m,f.idle _ (fun g => m (f.visited_room g)),add_zero,add_zero]

theorem outside_price (n : k ∉ r.d.below h) (ne : k ≠ h) :
    (s).d.q k = r.d.q k := by
  have z : k ∉ t.seen := fun e => n (f.seen_below e)
  simp [State.move,Wood.swing,z,ne.symm]

theorem other_tip (hk : k ∈ r.d.cuts) (ne : k ≠ h) :
    (s).d.a (I.f.mate k) = r.d.a (I.f.mate k) := by
  have ns : I.f.mate k ∉ t.seen :=
    fun e => f.lam.ok.tag (f.lam.bank hk) (f.lam.bank (f.cut e))
  have nr : I.f.mate k ∉ t.roots := by rw [f.tip_root hk]; simp [ne.symm]
  simp [State.move,Wood.deltaA,Wood.swing,ns,nr]

end Forest

end LDMI
