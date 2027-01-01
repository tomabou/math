import LDMI.Augment

/-! Persistence of the internal witnesses of old cuts when a search
wraps a region or grafts a new top cut. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {x y i j k h b g : V} {J P U : Finset V}
set_option linter.unusedSectionVars false

namespace Wrap
variable (w : Wrap I r J U b x g)
include w
local notation "s" => r.wrap I.f J U b x g

theorem below_more (hk : k ∈ J) :
    (s).d.below k = insert b (r.d.below k) := by
  have n : I.f.mate b ∉ r.d.cuts := fun h => w.free.2 (w.old.bud_live h)
  rw [Dual.below,Dual.below,w.under hk,w.cuts]
  grind

theorem enlarge_at (hk : k ∈ r.d.cuts) (m : k ∈ J) :
    Enlarge I r s (.inner k) b :=
  ⟨Focus.of_inner w.old hk,Focus.of_inner w.ordinary (w.more hk),w.below_more m,
    w.reals hk,rfl,w.fresh,w.free,w.zero,fun _ => w.a,
    fun _ hh => w.q ((Site.inner k).label_sub r hh),
    fun _ hh _ => w.iff_old ((Site.inner k).label_sub r hh),fun _ => w.minor⟩

theorem seeded (hk : k ∈ r.d.cuts) (a : Seeded I r k) : Seeded I s k := by
  intro i hi
  rw [w.reals hk] at hi
  obtain ⟨y,hy,G,_,v⟩ := a.get hi
  refine ⟨y,hy,I.f.mate k,G,?_⟩
  by_cases m : k ∈ J
  · exact (w.enlarge_at hk m).extend v
  have p := w.keeps hk m
  exact v.other (Focus.of_inner w.ordinary (w.more hk)) (w.reals hk) p.below
    (fun _ h => w.a (w.old.body hk h)) (fun _ h => w.q (Dual.mem_below.mp h).1)
    p.child (fun _ u _ t => w.bag_same hk m (r.d.under k u) (r.d.under k t))

end Wrap

theorem Graft.seeded (u : Graft I r b x) (hk : k ∈ r.d.cuts)
    (a : Seeded I r k) (n : k ∉ r.d.bag b) : Seeded I (r.graft b x) k := by
  intro i hi
  obtain ⟨y,hy,G,h,v⟩ := a.get hi
  refine ⟨y,hy,I.f.mate k,G,?_⟩
  by_cases m : b ∈ r.d.inside k
  · exact v.graft u (Dual.mem_below.mpr ⟨u.cut,m⟩)
      (fun e => u.old.lam.not_real u.cut (e ▸ v.real_sub h))
  have ne : k ≠ b := fun e => n (e.symm ▸ r.d.center _)
  have dis : Disjoint (r.d.bag k) (r.d.bag b) :=
    ((u.old.lam.nest k hk b u.cut ne).resolve_left
      (fun e => n (r.d.under b (e (r.d.center k))))).resolve_left (fun e => m (e (r.d.center b)))
  have free : ∀ i ∈ r.d.inside k, i ∉ r.d.inside b :=
    fun _ p q => disjoint_left.mp dis (r.d.under k p) (r.d.under b q)
  exact v.other (Focus.of_inner u.ordinary hk) rfl rfl (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ p _ q => u.outer (free _ p) (free _ q))

end LDMI
