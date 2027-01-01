import LDMI.Witness

/-! Both insertion and expansion are handled by the same comparison
of a small region and a region containing one more zero-price cut. -/
open Finset
open scoped symmDiff
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {z : Site V} {x y i j k b h u v s g : V} {d : Dual V W}
  {Q P S J L T G U : Finset V}
set_option linter.unusedSectionVars false

structure Enlarge (I : Problem V K W) (r R : State V K W) (z : Site V) (b : V) : Prop where
  small : Focus I r z
  big : Focus I R z
  labels : z.labels R = insert b (z.labels r)
  real : z.real R I.f = z.real r I.f
  roots : z.roots R I.f = z.roots r I.f
  new : b ∉ r.d.cuts
  free : b ∉ r.live I.f ∧ I.f.mate b ∉ r.live I.f
  zero : R.d.q b = 0
  a : ∀ i ∈ r.live I.f, R.d.a i = r.d.a i
  q : ∀ k ∈ z.labels r, R.d.q k = r.d.q k
  inside : ∀ k ∈ z.labels r, ∀ i ∈ r.live I.f, i ∈ R.d.inside k ↔ i ∈ r.d.inside k
  reg : ∀ P ⊆ r.live I.f, Reg R.A (insert b (insert (I.f.mate b) P)) ↔ Reg r.A P

namespace Enlarge
variable (e : Enlarge I r R z b)
include e
local notation "tip" => I.f.mate b

theorem rate (hi : i ∈ r.live I.f) : R.d.rate (z.labels R) i = r.d.rate (z.labels r) i := by
  have n : b ∉ z.labels r := fun h => e.new (z.label_sub r h)
  rw [Dual.rate,Dual.rate,e.a i hi,e.labels,sum_insert n,e.zero,ite_self,zero_add]
  congr 1
  apply sum_congr rfl
  intro k hk
  simp only [e.q k hk,e.inside k hk i hi]

theorem value (sub : G ⊆ I.f.real) : R.d.value G = r.d.value G :=
  sum_congr rfl fun i hi => e.a i (e.small.real_live (sub hi))

theorem sample (lx : x ∈ r.live I.f) :
    z.sample R I.f s G x = insert b (insert tip (z.sample r I.f s G x)) := by
  have := e.free
  rw [Site.sample,Site.sample,e.labels,Frame.aux_insert]; grind

theorem extend (a : Witness I r z s G x) : Witness I R z s G x := by
  have lx := a.room_live (a.core a.core_point)
  refine ⟨⟨e.big,by rw [e.roots]; exact a.root,by rw [e.real]; exact a.sub,a.pairs,
    ?_,?_⟩,?_⟩
  · rw [e.labels,Frame.aux_insert]; have := a.point; grind
  · rw [e.sample lx,e.reg _ a.live]; exact a.reg
  rw [e.rate lx,e.value a.real_sub,e.a _ (a.room_live (a.toFocus.roots a.root))]
  exact a.eq

theorem shrink (a : Witness I R z s G x) (lx : x ∈ r.live I.f) : Witness I r z s G x := by
  have root : s ∈ z.roots r I.f := by rw [← e.roots]; exact a.root
  have sub : G ⊆ z.real r I.f := by rw [← e.real]; exact a.sub
  have pt : x ∈ G ∪ I.f.aux (z.labels r) := by
    have u0 := a.point
    rw [e.labels,Frame.aux_insert] at u0
    have := e.free; grind
  have ac : Account I r z s x (G ∪ I.f.aux (z.labels r)) :=
    ⟨e.small,root,union_subset_union sub (Subset.refl _),
      ⟨a.pairs.union (a.lam.ok.aux_paired ((z.label_sub r).trans e.small.lam.bank)),
        fun _ hk _ => mem_union_right _ (I.f.aux_bud hk)⟩,pt⟩
  have lv : z.sample r I.f s G x ⊆ r.live I.f := ac.room0.trans ac.room_live
  refine ⟨⟨e.small,root,sub,a.pairs,pt,?_⟩,?_⟩
  · rw [← e.reg _ lv,← e.sample lx]; exact a.reg
  rw [← e.rate lx,← e.value a.real_sub,← e.a _ (e.small.room_live (e.small.roots root))]
  exact a.eq
end Enlarge

theorem Wrap.minor (w : Wrap I r J U b x g) (sub : P ⊆ r.live I.f) :
    Reg (r.wrap I.f J U b x g).A (insert b (insert (I.f.mate b) P)) ↔ Reg r.A P := by
  refine (w.pp.reg w.altB w.alt _).trans ?_
  rw [show ({b,I.f.mate b} : Finset V) ∆ insert b (insert (I.f.mate b) P) = P by
    have := w.free; grind]
  exact reg_congr (fun _ hi _ hj => w.e_old (sub hi) (sub hj))

theorem Insert.enlarge (w : Insert I r z U b x g) :
    Enlarge I r (r.wrap I.f (z.sky r) U b x g) z b :=
  ⟨w.focus,w.result,w.labels,w.real,w.roots,w.fresh,w.free,w.zero,fun _ => w.a,
    fun _ hk => w.q (z.label_sub r hk),fun _ hk _ => w.iff_old (z.label_sub r hk),
    fun _ => w.minor⟩

theorem Expand.minor (e : Expand I r b) (sub : P ⊆ (r.expand I.f b).live I.f) :
    Reg r.A (insert b (insert (I.f.mate b) P)) ↔ Reg (r.expand I.f b).A P := by
  have p := pivot_correct e.old.alt (e.old.norm.edge _ e.cut)
  have h := p.reg e.old.alt e.alt P
  rw [e.live] at sub
  rw [show ({b,I.f.mate b} : Finset V) ∆ P = insert b (insert (I.f.mate b) P) by grind] at h
  exact h.symm

theorem Expand.enlarge (e : Expand I r b) (u : Focus I r z) (v : Focus I (r.expand I.f b) z)
    (g : b ∈ z.labels r) (eq : z.labels (r.expand I.f b) = (z.labels r).erase b) :
    Enlarge I (r.expand I.f b) r z b := by
  refine ⟨v,u,by rw [eq,insert_erase g],?_,?_,notMem_erase _ _,by rw [e.live]; grind,
    e.zero,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ hi => (e.right_iff hi).symm,
    fun _ => e.minor⟩
  · cases z
    · rfl
    exact (e.old.lam.reals_trim (erase_subset ..) _).symm
  cases z <;> rfl

theorem Unwrap.enlarge (e : Unwrap I r z b) : Enlarge I (r.expand I.f b) r z b :=
  e.toExpand.enlarge e.focus e.result (z.top_sub r e.maximal) e.labels

theorem Witness.graft (a : Witness I r z s G x) (g : Graft I r b y)
    (hk : b ∈ z.labels r) (n : x ≠ b) : Witness I (r.graft b y) z s G x := by
  have l : z.labels (r.graft b y) = z.labels r := by cases z <;> rfl
  have rt : z.roots (r.graft b y) I.f = z.roots r I.f := by cases z <;> rfl
  have re : z.real (r.graft b y) I.f = z.real r I.f := by cases z <;> rfl
  refine ⟨⟨⟨g.ordinary,by cases z <;> exact a.opened⟩,by rw [rt]; exact a.root,
    by rw [re]; exact a.sub,a.pairs,by rw [l]; exact a.point,?_⟩,by rw [l]; exact a.eq⟩
  have m : b ∈ z.sample r I.f s G x :=
    mem_erase.mpr ⟨n.symm,mem_insert_of_mem (mem_union_right _ (I.f.aux_bud hk))⟩
  rw [Site.sample,l]
  exact (reg_shear_mem g.old.alt m g.cb).mpr a.reg

end LDMI
