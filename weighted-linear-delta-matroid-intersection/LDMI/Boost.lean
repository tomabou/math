import LDMI.Span
import LDMI.Recover

/-! Output of a successful global search. Also record the analogous
one-root construction needed only for the progress proof. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j k h b u v : V} {t : Wood V}
  {P Q R : Finset V}
set_option linter.unusedSectionVars false

def Wood.bridge (t : Wood V) (u v h k : V) :=
  t.run (t.branch u v) h u ∪ t.run (t.branch v u) k v

structure Boost (I : Problem V K W) (r : State V K W) (P : Finset V) : Prop where
  old : Ordinary I r
  sub : P ⊆ r.live I.f
  two : (P ∩ r.S).card = 2
  packed : Packed I.f r.d r.d.cuts (P \ r.S)
  certain : Certain r.d r.A r.d.cuts P

namespace Boost
variable (g : Boost I r P)
include g

theorem mate (hi : i ∈ P) (n : i ∈ I.f.core r.d.cuts) : I.f.mate i ∈ P :=
  (mem_sdiff.mp (g.packed.paired.mem
    (mem_sdiff.mpr ⟨hi,disjoint_left.mp g.old.disjoint n⟩))).1

theorem real : I.Choice (P ∩ I.f.real) := by
  have e : P ∩ I.f.real = (P \ r.S) ∩ I.f.real := by
    have n := g.old.disjoint
    unfold Frame.core at n; grind
  exact ⟨inter_subset_right,by rw [e]; exact g.packed.paired.inter g.old.lam.ok.paired⟩

theorem bud_iff (hk : k ∈ r.d.cuts) : k ∈ P ↔ I.f.mate k ∈ P := by
  refine ⟨fun m => g.mate m (mem_union_right _ (I.f.aux_bud hk)),?_⟩
  intro e
  have h := g.mate e (mem_union_right _ (I.f.aux_tip hk))
  rwa [g.old.lam.ok.inv] at h

theorem hit (hk : k ∈ r.d.cuts) : (P ∩ r.d.inside k).Nonempty ↔ k ∈ P := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨e,m⟩ := mem_inter.mp hi
    have n := disjoint_left.mp g.old.disjoint (g.old.lam.sub _ hk (r.d.under k m))
    exact (mem_sdiff.mp (g.packed.covers _ hk ⟨i,mem_inter.mpr ⟨mem_sdiff.mpr ⟨e,n⟩,m⟩⟩)).1
  · intro e
    exact ⟨_,mem_inter.mpr ⟨(g.bud_iff hk).mp e,g.old.lam.tip hk⟩⟩

theorem rigid : ∃ m, Rigid (Edge r.A) P m ∧ Sharp r.d r.d.cuts P m ∧ r.d.TM r.A P m :=
  g.certain.rigid g.old.valid g.sub

theorem paid : r.d.Paid r.A P := by
  obtain ⟨m,h,_,e⟩ := g.rigid
  exact ⟨h.reg g.old.alt,e.eq g.old.valid g.sub⟩
end Boost

theorem Fork.augment (f : Fork t u v h k) (c : Meet r t u v) (a : Forest I r z t)
    (rh : h ∈ t.roots) (rk : k ∈ t.roots) :
    z = .all ∧ Boost I r (t.bridge u v h k) := by
  have e := f.diff
  have ez : z = .all := by
    cases z
    · rfl
    · rw [a.roots_eq,Site.roots_inner,mem_singleton] at rh rk
      exact False.elim (e (rh.trans rk.symm))
  refine ⟨ez,?_⟩
  subst z
  have p := f.left.arm a
  have q := f.right.arm a
  have u0 := a.end_out c.left
  have v0 := a.end_out c.right
  have m := c.two a p q (f.disj a (f.distinct a rh rk))
  rw [a.root_own rh] at p
  rw [a.root_own rk] at q
  obtain ⟨X,px,sx,ex⟩ := p.rooted a u0 rh
  obtain ⟨Y,py,sy,ey⟩ := q.rooted a v0 rk
  have sub : X ∪ Y ⊆ I.f.core r.d.cuts := union_subset sx sy
  have d := a.toOrdinary.disjoint.mono_left sub
  rw [a.roots_eq,Site.roots_all] at rh rk
  refine ⟨a.toOrdinary,union_subset (p.room a u0) (q.room a v0),?_,?_,m⟩ <;>
    rw [Wood.bridge,ex,ey]
  · rw [show (insert h X ∪ insert k Y) ∩ r.S = {h,k} by grind,card_pair e]
  · rw [show (insert h X ∪ insert k Y) \ r.S = X ∪ Y by grind]
    exact px.union py

theorem Forest.root_route (a : Forest I r z t) (hx : x ∈ t.active) :
    ∃ h ∈ z.roots r I.f, ∃ Q ⊆ z.core r I.f,
      Packed I.f r.d (z.labels r) Q ∧
      Firm r.d r.A (z.labels r) (insert h Q) x {x} := by
  obtain ⟨h,hr,g⟩ := a.trail hx
  have p := g.arm a
  rw [a.root_own hr] at p
  obtain ⟨Q,pk,sub,e⟩ := p.rooted a (a.end_out hx) hr
  exact ⟨h,a.roots_eq ▸ hr,Q,sub,pk,e ▸ p.private_exit a (a.end_out hx) (a.last_private hx)⟩

end LDMI
