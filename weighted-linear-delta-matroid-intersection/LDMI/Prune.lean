import LDMI.Seeded

/-! Expanding an unused zero-price cut before an augmentation. A
surviving internal witness either loses the eliminated pair or has
an unchanged minor. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {x y i j k h b : V} {m : V → V} {P Q G : Finset V}
set_option linter.unusedSectionVars false

namespace Expand
variable (e : Expand I r b)
include e
local notation "s" => r.expand I.f b
local notation "tip" => I.f.mate b

theorem reals (h : V) : (s).d.reals I.f h = r.d.reals I.f h :=
  e.old.lam.reals_trim (erase_subset ..) _

theorem below (h : V) : (s).d.below h = (r.d.below h).erase b := by
  have n : tip ∉ r.d.cuts :=
    fun g => e.old.lam.ok.tag (e.old.lam.bank e.cut) (e.old.lam.bank g)
  rw [Dual.below,Dual.below,e.inside]
  change r.d.cuts.erase b ∩ _ = _
  grind

theorem rich (a : Rich I.f r.d h) : Rich I.f (s).d h := by
  intro k hk
  rw [e.below] at hk
  obtain ⟨i,hi,n⟩ := a k (mem_erase.mp hk).2
  rw [e.reals h]
  exact ⟨i,hi,fun g => n (e.before g)⟩

theorem seeded (hk : h ∈ (s).d.cuts) (a : Seeded I r h) : Seeded I s h := by
  intro i hi
  rw [e.reals h] at hi
  obtain ⟨x,hx,G,mem,w⟩ := a.get hi
  have u0 := Focus.of_inner e.ordinary hk
  refine ⟨x,hx,I.f.mate h,G,?_⟩
  by_cases n : b ∈ r.d.inside h
  · have z := e.enlarge w.toFocus u0 (Dual.mem_below.mpr ⟨e.cut,n⟩) (e.below h)
    exact z.shrink w (e.ordinary.real_live (w.real_sub mem))
  have p := e.keeps hk n
  refine w.other u0 (e.reals h) p.below (fun _ _ => rfl) (fun _ _ => rfl) p.child ?_
  intro i hi j hj
  rw [← p.inside] at hi hj
  exact e.same_bag hk n ((s).d.under _ hi) ((s).d.under _ hj)

theorem stock (a : Stock I r) : Stock I s :=
  fun h hh => ⟨e.rich (a h (e.oldcut hh)).1,e.seeded hh (a h (e.oldcut hh)).2⟩

theorem untouched (g : Boost I r P) (n : b ∉ P) :
    Disjoint P (r.d.bag b) := by
  apply disjoint_left.mpr
  intro i hi m
  rcases Dual.mem_bag.mp m with he|he
  · exact n (he ▸ hi)
  exact n ((g.hit e.cut).mp ⟨i,mem_inter.mpr ⟨hi,he⟩⟩)

theorem active_set (g : Boost I r P) (n : b ∉ P) : P ⊆ (s).live I.f := by
  rw [e.live]
  have := g.sub
  have u : tip ∉ P := fun h => n ((g.bud_iff e.cut).mpr h)
  grind

theorem boost (g : Boost I r P) (n : b ∉ P) : Boost I s P := by
  have sub := e.active_set g n
  have v0 := e.untouched g n
  have edge : ∀ i ∈ P, ∀ j ∈ P, (s).d.Tight (s).A i j ↔ r.d.Tight r.A i j := by
    intro i hi j hj
    rw [Dual.Tight,Dual.Tight,e.dist (sub hi) (sub hj),Edge,
      e.same (sub hi) (sub hj) (iff_of_false
        (fun a => disjoint_left.mp v0 hi (r.d.under _ a))
        (fun a => disjoint_left.mp v0 hj (r.d.under _ a)))]
    rfl
  have eq : ∀ k, P ∩ (s).d.inside k = P ∩ r.d.inside k := by
    intro k
    ext i
    simp only [mem_inter]
    exact and_congr_right fun h => e.right_iff (sub h)
  have back : ∀ m, Accept (s).d (s).A (s).d.cuts P ∅ m →
      Accept r.d r.A r.d.cuts P ∅ m := by
    intro m a
    refine ⟨⟨a.partialM.mono (fun _ hi _ hj => (edge _ hi _ hj).mp),?_⟩,a.holes⟩
    intro k hk pos
    have nk : k ≠ b := fun h => pos.ne' (by rw [h]; exact e.zero)
    rw [← eq]
    exact a.cap k (mem_erase.mpr ⟨nk,hk⟩) pos
  refine ⟨e.ordinary,sub,g.two,⟨g.packed.paired,?_⟩,?_,fun m hm l hl =>
    g.certain.agree _ (back _ hm) _ (back _ hl)⟩
  · rintro k hk ⟨i,hi⟩
    obtain ⟨u,v⟩ := mem_inter.mp hi
    exact g.packed.covers k (e.oldcut hk) ⟨i,mem_inter.mpr ⟨u,e.before v⟩⟩
  obtain ⟨m,h,l⟩ := g.certain.solid
  refine ⟨m,h.mono (fun _ hi _ hj => (edge _ hi _ hj).mpr),?_⟩
  intro k hk
  rw [eq]; exact l k (e.oldcut hk)
end Expand

structure Prepared (I : Problem V K W) (r : State V K W) (P : Finset V) : Prop
    extends Boost I r P where
  stock : Stock I r
  positive : ∀ b ∈ r.d.cuts, b ∉ P → 0 < r.d.q b

end LDMI
