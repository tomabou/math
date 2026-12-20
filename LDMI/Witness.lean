import LDMI.Account

/-! Rooted certificates used for progress and for rebuilding. Their
index sets include every auxiliary pair in the current region. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j k h u v s : V} {d : Dual V W} {A : Mat V K}
  {Q P S J L T G : Finset V} {δ : W} {t : Wood V}
set_option linter.unusedSectionVars false

def Site.sample (z : Site V) (r : State V K W) (f : Frame V) (s : V) (G : Finset V) (x : V) :=
  (insert s (G ∪ f.aux (z.labels r))).erase x

structure Probe (I : Problem V K W) (r : State V K W) (z : Site V) (s : V) (G : Finset V) (x : V)
    : Prop extends Focus I r z where
  root : s ∈ z.roots r I.f
  sub : G ⊆ z.real r I.f
  pairs : Paired I.f.mate G
  point : x ∈ G ∪ I.f.aux (z.labels r)
  reg : Reg r.A (z.sample r I.f s G x)

structure Witness (I : Problem V K W) (r : State V K W) (z : Site V) (s : V) (G : Finset V) (x : V)
    : Prop extends Probe I r z s G x where
  eq : r.d.a s + r.d.value G = r.d.rate (z.labels r) x

def Marked (I : Problem V K W) (r : State V K W) (z : Site V) (x : V) :=
  ∃ s G, Witness I r z s G x

namespace Probe
variable (a : Probe I r z s G x)
include a

theorem acc : Account I r z s x (G ∪ I.f.aux (z.labels r)) := by
  refine ⟨a.toFocus,a.root,union_subset_union a.sub (Subset.refl _),⟨?_,?_⟩,a.point⟩
  · exact a.pairs.union (a.lam.ok.aux_paired ((z.label_sub r).trans a.lam.bank))
  exact fun k hk _ => mem_union_right _ (I.f.aux_bud hk)

theorem core_point : x ∈ z.core r I.f := a.acc.sub a.point
theorem real_sub : G ⊆ I.f.real := a.sub.trans (z.real_sub ..)
theorem live : z.sample r I.f s G x ⊆ r.live I.f := a.acc.room0.trans a.room_live
theorem gap : r.d.value (z.sample r I.f s G x) - r.d.tax (z.sample r I.f s G x) =
    r.d.a s + r.d.value G - r.d.rate (z.labels r) x := by
  have u0 := a.lam.ok.aux_real ((z.label_sub r).trans a.lam.bank)
  have v0 := a.real_sub
  have h := a.acc.gap
  rw [show (G ∪ I.f.aux (z.labels r)) ∩ I.f.real = G by grind] at h
  exact h

theorem paid (h : r.d.Paid r.A (z.sample r I.f s G x)) :
    Witness I r z s G x := ⟨a,sub_eq_zero.mp (a.gap.symm.trans (sub_eq_zero.mpr h.2))⟩

theorem bound : r.d.rate (z.labels r) x ≤ r.d.a s + r.d.value G := by
  apply sub_nonneg.mp
  rw [← a.gap]
  exact sub_nonneg.mpr (a.valid.reg_bound a.alt a.live a.reg)

end Probe

theorem Witness.paid (a : Witness I r z s G x) : r.d.Paid r.A (z.sample r I.f s G x) :=
  ⟨a.reg,sub_eq_zero.mp (a.gap.trans (sub_eq_zero.mpr a.eq))⟩

theorem Account.witness (a : Account I r z s x Q) (h : Firm r.d r.A (z.labels r) (insert s Q) x {x}) :
    Witness I r z s (Q ∩ I.f.real) x := by
  have p := a.toFocus.pinned a.whole h
  refine ⟨⟨a.toFocus,a.root,?_,a.pack.paired.inter a.lam.ok.paired,?_,a.complete.mpr p.1⟩,
    sub_eq_zero.mp (a.gap.symm.trans (sub_eq_zero.mpr p.2))⟩
  · intro i hi
    obtain ⟨e,g⟩ := mem_inter.mp hi
    exact a.real_in g (a.core (a.sub e))
  · have e := a.mem
    have q := mem_union.mp (a.sub e)
    exact mem_union.mpr (q.imp_left fun g => mem_inter.mpr ⟨e,z.real_sub _ _ g⟩)

theorem Forest.marked (f : Forest I r z t) (hi : i ∈ t.active) (n : i ∉ t.roots) :
    Marked I r z i := by
  obtain ⟨s,hs,Q,sub,p,h⟩ := f.root_route hi
  have nx : i ≠ s := fun e => n (by rw [f.roots_eq,e]; exact hs)
  have a : Account I r z s i Q := ⟨f.toFocus,hs,sub,p,(mem_insert.mp h.mem).resolve_left nx⟩
  exact ⟨_,_,a.witness h⟩

theorem Forest.real_value (f : Forest I r z t) (sub : G ⊆ I.f.real) (δ : W) :
    (r.move z t δ).d.value G = r.d.value G := by
  apply sum_congr rfl
  intro i hi
  simp [State.move,f.no_delta (sub hi)]

theorem Witness.move (a : Witness I r z s G x) (f : Forest I r z t)
    (w : Width I r z t δ) :
    t.outlet r.d x ∧ Witness I (r.move z t δ) z s G x := by
  have b : Probe I (r.move z t δ) z s G x := by
    refine ⟨f.move_correct w,by rw [Site.roots_move]; exact a.root,by rw [Site.real_move]; exact a.sub,a.pairs,
      by rw [Site.labels_move]; exact a.point,?_⟩
    rw [Site.sample,Site.labels_move]; exact a.reg
  have rt : s ∈ t.roots := by rw [f.roots_eq]; exact a.root
  have h := b.bound
  rw [Site.labels_move,f.rate_move,f.real_value a.real_sub,f.root_shift rt] at h
  have u : t.outlet r.d x := by
    by_contra n
    rw [Wood.drift,if_neg n] at h
    split at h <;> linarith only [a.eq,w.pos,h]
  refine ⟨u,b,?_⟩
  rw [Site.labels_move,f.rate_move,f.real_value a.real_sub,f.root_shift rt,Wood.drift,if_pos u]
  linarith only [a.eq]

theorem Marked.move (a : Marked I r z x) (f : Forest I r z t) (w : Width I r z t δ) :
    t.outlet r.d x ∧ Marked I (r.move z t δ) z x := by
  obtain ⟨s,G,b⟩ := a
  obtain ⟨e,h⟩ := b.move f w
  exact ⟨e,s,G,h⟩

end LDMI
