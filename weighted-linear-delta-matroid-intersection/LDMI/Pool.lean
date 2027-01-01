import LDMI.Outer

/-! Pending old cut labels form an upward closed set. New cuts carry
menus. Old ones carry internal certificates instead. No old/new tag
is encoded in an arithmetic register. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {t : Wood V} {x i j k h b : V} {δ : W} {J S : Finset V} {U : V → Menu V}
set_option linter.unusedSectionVars false

structure Pool (I : Problem V K W) (r : State V K W) (J : Finset V)
    (U : V → Menu V) : Prop extends Ordinary I r where
  sub : J ⊆ r.d.cuts
  up : ∀ k ∈ J, ∀ h ∈ r.d.cuts, k ∈ r.d.inside h → h ∈ J
  seeds : ∀ k ∈ J, Seeded I r k
  equip : Equipped I.f r U (r.d.cuts \ J)
  cap : J.card ≤ 2 * I.f.real.card

structure Pending (I : Problem V K W) (r : State V K W) (J : Finset V)
    (U : V → Menu V) : Prop extends Pool I r J U where
  positive : ∀ k ∈ J, 0 < r.d.q k
  clean : ∀ k ∈ r.d.top (r.d.cuts \ J), 0 < r.d.q k

structure During (I : Problem V K W) (r : State V K W) (J : Finset V)
    (U : V → Menu V) (h : V) : Prop extends Pool I r J U where
  now : h ∈ J
  bottom : ∀ k ∈ J, k ∉ r.d.inside h
  rest : ∀ k ∈ J, k ≠ h → 0 < r.d.q k
  remote : ∀ k ∈ r.d.top (r.d.cuts \ J), k ∉ r.d.below h → 0 < r.d.q k

theorem Repaired.pending (a : Repaired I S r) (U : V → Menu V) :
    Pending I r r.d.cuts U := by
  have cap := a.ordinary.lam.count (Subset.refl _) (fun _ hk => (a.stock _ hk).1)
    (L := I.f.real) (fun _ _ => inter_subset_left)
  refine ⟨⟨a.ordinary,Subset.refl _,fun _ _ _ hk _ => hk,fun _ hk => (a.stock _ hk).2,
    ?_,cap⟩,a.pos,?_⟩
  · intro i hi; exact False.elim ((mem_sdiff.mp hi).2 (mem_sdiff.mp hi).1)
  intro i hi; exact a.pos _ (mem_sdiff.mp (Dual.mem_top.mp hi).1).1

namespace Pool
variable (a : Pool I r J U)
include a

theorem space (big : Roomy I.f) (h : V) : Space I r (.inner h) := by
  have c := a.equip.size a.lam sdiff_subset
  rw [card_sdiff_of_subset a.sub] at c
  have q := a.cap
  have e := card_le_card ((Site.inner h).real_sub r I.f)
  have p := card_le_card (show r.d.cuts \ (Site.inner h).labels r ⊆ r.d.cuts from sdiff_subset)
  unfold Roomy at big
  unfold Space
  omega

theorem disjoint (hh : h ∈ J) (hk : k ∈ r.d.cuts \ J) (n : k ∉ r.d.below h) :
    Disjoint (r.d.bag k) (r.d.inside h) := by
  obtain ⟨q,m⟩ := mem_sdiff.mp hk
  have b : h ≠ k := fun e => m (e ▸ hh)
  exact (a.lam.disjoint q (a.sub hh) b (fun p => m (a.up h hh k q p))
    (fun p => n (Dual.mem_below.mpr ⟨q,p⟩))).mono_right (r.d.under _)

theorem off_sky (hh : h ∈ J) (hk : k ∈ r.d.cuts \ J) :
    k ∉ (Site.inner h).sky r := by
  intro e
  obtain ⟨q,m⟩ := mem_sdiff.mp hk
  rcases Dual.mem_bag.mp (mem_filter.mp e).2 with eq|p
  · exact m (eq ▸ hh)
  exact m (a.up h hh k q p)

theorem finished (e : J = ∅) : Equipped I.f r U r.d.cuts := by
  simpa only [e,sdiff_empty] using a.equip

end Pool

namespace During
variable (a : During I r J U h)
include a

theorem cut : h ∈ r.d.cuts := a.sub a.now
theorem focus : Focus I r (.inner h) := Focus.of_inner a.toOrdinary a.cut

theorem new_only : r.d.below h ⊆ r.d.cuts \ J := by
  intro k hk
  obtain ⟨m,p⟩ := Dual.mem_below.mp hk
  exact mem_sdiff.mpr ⟨m,fun q => a.bottom k q p⟩

theorem local_equip : Equipped I.f r U ((Site.inner h).labels r) :=
  fun _ hk => a.equip _ (a.new_only hk)

theorem old_off (hk : k ∈ J) : k ∉ r.d.below h :=
  fun e => a.bottom k hk (Dual.mem_below.mp e).2

theorem inside_top (hk : k ∈ (Site.inner h).top r) :
    k ∈ r.d.top (r.d.cuts \ J) := by
  obtain ⟨m,p⟩ := Site.mem_top.mp hk
  refine Dual.mem_top.mpr ⟨a.new_only m,?_⟩
  intro i hi e
  by_cases g : i ∈ r.d.below h
  · exact p _ g e
  exact disjoint_left.mp (a.toPool.disjoint a.now hi g) (r.d.under _ e)
    (Dual.mem_below.mp m).2

theorem local_top (hk : k ∈ r.d.top (r.d.cuts \ J)) (l : k ∈ r.d.below h) :
    k ∈ (Site.inner h).top r :=
  Site.mem_top.mpr ⟨l,fun _ m => (Dual.mem_top.mp hk).2 _ (a.new_only m)⟩

theorem local_bag (hk : k ∈ r.d.below h) (hi : i ∈ J) : i ∉ r.d.bag k :=
  fun p => a.bottom i hi (a.lam.pack a.cut (Dual.mem_below.mp hk).1 (Dual.mem_below.mp hk).2 p)

end During

theorem Pending.start (a : Pending I r J U) (hh : h ∈ J) (bottom : ∀ k ∈ J, k ∉ r.d.inside h) :
    During I r J U h :=
  ⟨a.toPool,hh,bottom,fun i hi _ => a.positive i hi,fun i hi _ => a.clean i hi⟩

end LDMI
