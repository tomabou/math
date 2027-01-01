import LDMI.Bundle

/-! The first flower around an exposed pair. -/

open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {J U : Finset V} {x y i j g k b : V} {t : Wood V}
  {d : Dual V W} {A : Mat V K}
set_option linter.unusedSectionVars false

def Menu.seed (f : Frame V) (b g : V) : Menu V :=
  ⟨{f.mate g},fun _ _ => false,fun _ =>
    {f.mate b,g,f.mate g}⟩

theorem Locked.three (a : Alt A) (e : d.Tight A x y) (h : i ≠ x) (n : i ≠ y) :
    Locked d A ∅ i {i} ⟨{x,y,i},link x y id⟩ := by
  have ne := a.ne e.1
  have erase : ({x,y,i} : Finset V).erase i = {x,y} := by grind
  refine ⟨⟨by simp,by simp [link,h,n],?_,by simp⟩,?_⟩
  · dsimp only
    rw [erase]
    exact (show Match (d.Tight A) ∅ id from by simp).link (notMem_empty _) (notMem_empty _)
      ne e (d.flip a e)
  · intro m l p
    simp only at p ⊢
    have u : ports {x,y,i} m = {i} := by
      have z := l.partialM.parity
      simp only [card_insert_of_notMem (show x ∉ ({y,i} : Finset V) by grind),
        card_pair (Ne.symm n)] at z
      by_contra no
      have : ports {x,y,i} m = ∅ := by grind
      simp [this] at z
    refine ⟨u,?_⟩
    have a := l.partialM.single u
    rw [erase] at a ⊢
    intro j hj
    have hj' := a.mem hj
    have nj := a.ne hj
    unfold link
    split_ifs <;> grind

structure Sprout (I : Problem V K W) (r : State V K W) (z : Site V) (t : Wood V)
    (b x g : V) : Prop where
  forest : Forest I r z t
  free : b ∈ I.f.bank \ r.d.cuts
  act : x ∈ t.active
  bare : g ∈ z.bare r I.f
  edge : r.d.Tight r.A x g
  early : ∀ y ∈ t.active, t.lt y x → ∀ i ∈ ({g,I.f.mate g} : Finset V), ¬r.d.Tight r.A y i

def Wood.sprout (t : Wood V) (f : Frame V) (b x g : V) : Extension V :=
  Extension.front ∅ b x (Menu.seed f b g) (appendOrder t.active t.lt (fun _ _ => false))

namespace Sprout
variable (p : Sprout I r z t b x g)
include p
local notation "U₀" => ({g,I.f.mate g} : Finset V)
local notation "s" => r.wrap I.f (z.sky r) U₀ b x g
local notation "tip" => I.f.mate b
local notation "q" => Menu.seed I.f b g

theorem real : g ∈ I.f.real := z.real_sub _ _ (Site.mem_bare.mp p.bare).1

theorem pair_bare : U₀ ⊆ z.bare r I.f := by
  have m := p.forest.bare_paired.mem p.bare
  have := p.bare
  grind

theorem idle : Disjoint t.active U₀ :=
  disjoint_left.mpr fun _ e h => p.forest.bare_idle (p.pair_bare h) e

theorem ins : Insert I r z U₀ b x g :=
  ⟨⟨p.forest.toOrdinary,p.forest.bare_seat p.bare,(mem_sdiff.mp p.free).1,
    (mem_sdiff.mp p.free).2,p.forest.active_live p.act,disjoint_left.mp p.idle p.act,
    mem_insert_self ..,p.edge⟩,p.forest.opened⟩

theorem no (hk : k ∈ r.d.cuts) : k ∉ U₀ :=
  fun e => p.forest.lam.not_real hk (z.real_sub _ _ (Site.mem_bare.mp (p.pair_bare e)).1)

theorem leaf : (s).d.below b = ∅ := by
  rw [p.ins.below]
  exact disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun _ hk => p.no hk)

theorem order : Ordered (q).keys (q).lt := Menu.point_order _

theorem ready : Ready I.f (s).d (s).A ((s).live I.f) b q := by
  have w := p.ins
  have g0 := p.forest.lam.ok.paired
  have g1 := g0.mem p.real
  have mg := g0.ne p.real
  have mt := w.lt (p.forest.toOrdinary.real_live g1)
  have bd := w.lt w.g_live
  have em := p.leaf
  have c : Carries I.f (s).d b (insert tip U₀) := by
    refine ⟨w.inside.symm.subset,mem_insert_self ..,?_,by rw [em]; simp⟩
    rw [← w.inside]
    exact w.lam.paired _ w.cut
  have l : Locked (s).d (s).A ((s).d.below b) (I.f.mate g) {I.f.mate g}
      ⟨(q).path (I.f.mate g),link tip g id⟩ := by
    rw [em]
    exact Locked.three w.alt w.child mt mg
  refine ⟨⟨?_,?_,?_,p.order,?_,?_⟩,?_,?_⟩
  · rw [w.inside]; simp [Menu.seed]
  · simp [Menu.seed,Ne.symm mt]
  · exact ⟨_,mem_inter.mpr ⟨mem_singleton_self _,g1⟩⟩
  · intro y hy
    have u : y = I.f.mate g := mem_singleton.mp hy
    subst y
    refine ⟨c,link tip g id,?_⟩
    rw [show (q).suffix (I.f.mate g) = {I.f.mate g} by simp [Menu.suffix,Menu.seed]]
    exact l
  · intro i hi
    obtain ⟨e,n⟩ := Dual.mem_reals.mp hi
    rw [w.iff_in (p.forest.toOrdinary.real_live e)] at n
    exact ⟨I.f.mate g,by grind,_,c,l⟩
  · unfold Rich; rw [em]; simp
  · intro i hi ni j hj nj edge
    rw [w.inside] at hi nj
    have m : i = g ∨ i = I.f.mate g := by grind
    rcases m with eq|eq
    · subst i
      rw [w.new_live] at hj
      by_cases he : j = b
      · subst j
        exact False.elim (((w.bud_iff_edge w.g_live).mp edge).1 w.enter)
      have old : j ∈ r.live I.f := by grind
      exact False.elim (w.alt.flip edge (w.isolate old (by grind)))
    exact mem_singleton.mpr eq

theorem bundle : Bundle I r z t ∅ U₀ b x g q (appendOrder t.active t.lt (q).lt) := by
  refine ⟨p.ins,p.forest,p.act,empty_subset _,?_,?_,p.early,p.ready,
    p.forest.ord.append p.order,?_⟩
  · intro k hk
    simp [p.no (z.top_cut _ hk)]
  · intro i hi e; exact False.elim (disjoint_left.mp p.idle hi e)
  · intro i hi j hj
    have n : i ∉ t.active := fun m => disjoint_left.mp p.idle m (show i ∈ U₀ from
      mem_insert_of_mem hi)
    have u : j ∉ t.active := fun m => disjoint_left.mp p.idle m (show j ∈ U₀ from
      mem_insert_of_mem hj)
    simp [appendOrder,n,u]

end Sprout
end LDMI
