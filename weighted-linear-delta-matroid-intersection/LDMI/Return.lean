import LDMI.Downward

/-! An inlet route is made from the opposite arm, the contact, and a
suffix of this arm. The exceptional inlet is added once, at the end.
After its hole is forced the other pieces form a closed rigid remainder. -/

open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j k h a b u v : V} {t : Wood V} {m : V → V}
  {J L R P Q S T X : Finset V}
set_option linter.unusedSectionVars false

def Wood.remainder (t : Wood V) (f : Frame V) (b h : V) (P Q : Finset V) :=
  {f.mate b} ∪ t.base h ∪ (P ∪ Q)

structure Turn (I : Problem V K W) (r : State V K W) (z : Site V) (t : Wood V)
    (J : Finset V) (a b u v h k : V) (L R P Q : Finset V) : Prop
    extends Gather I r z t J a b where
  left : Arm t u h L P
  right : Arm t v k R Q
  subL : L ⊆ J
  subR : R ⊆ J
  apart_nodes : Disjoint L R
  start : t.par h = t.par a
  rigid : Certain r.d r.A (z.labels r) (P ∪ Q)
  actL : u ∈ t.active
  actR : v ∈ t.active

namespace Turn
variable (c : Turn I r z t J a b u v h k L R P Q)
include c
local notation "U" => r.d.group J
local notation "H" => t.combine r z I.f J a b
local notation "tip" => I.f.mate b
local notation "D" => t.remainder I.f b h P Q

theorem headL : h ∈ J := c.subL c.left.start
theorem headR : k ∈ J := c.subR c.right.start
theorem seenL : h ∈ t.seen := c.sub c.headL
theorem seenR : k ∈ t.seen := c.sub c.headR
theorem ne : k ≠ h := fun e => disjoint_left.mp c.apart_nodes c.left.start (e ▸ c.right.start)

theorem subP : P ⊆ t.hull r.d L := c.left.sub c.tree (c.tree.end_out c.actL)
theorem subQ : Q ⊆ t.hull r.d R := c.right.sub c.tree (c.tree.end_out c.actR)
theorem subHead : t.base h ⊆ t.hull r.d L :=
  (c.tree.base_area c.seenL).trans (t.area_sub _ c.left.start)
theorem subK (o : InEnd I.f r.d t k T) : T ⊆ t.hull r.d R :=
  (o.sub.trans (Wood.enter_in c.seenR _)).trans (t.area_sub _ c.right.start)
theorem subBoth : P ∪ Q ⊆ U :=
  union_subset (c.subP.trans (c.group_sub c.subL)) (c.subQ.trans (c.group_sub c.subR))
theorem subBase : t.base h ⊆ U := c.subHead.trans (c.group_sub c.subL)
theorem subIn (o : InEnd I.f r.d t k T) : T ⊆ U :=
  (c.subK o).trans (c.group_sub c.subR)

theorem pair : Apart r.d (z.labels r) (t.hull r.d L) (t.hull r.d R) :=
  c.tree.separate (c.subL.trans c.nodes) (c.subR.trans c.nodes) c.apart_nodes

theorem left_free : Apart r.d (z.labels r) (t.enter r.d h) (P ∪ Q) :=
  (c.left.entrance c.tree (c.tree.end_out c.actL) c.seenL).union
    (c.pair.mono ((Wood.enter_in c.seenL _).trans (t.area_sub _ c.left.start)) c.subQ)

theorem right_free : Apart r.d (z.labels r) (t.enter r.d k) (t.base h ∪ (P ∪ Q)) := by
  have s := c.pair.symm.left ((Wood.enter_in c.seenR _).trans (t.area_sub _ c.right.start))
  exact (s.right c.subHead).union ((s.right c.subP).union
    (c.right.entrance c.tree (c.tree.end_out c.actR) c.seenR))

theorem no_lines (hi : i ∈ P ∪ Q) : ¬r.d.Tight r.A (t.par a) i := by
  rcases mem_union.mp hi with g|g
  · exact c.no_line c.left c.subL (c.tree.end_out c.actL) _ g
  exact c.no_line c.right c.subR (c.tree.end_out c.actR) _ g

theorem closed : Certain (H).d (H).A ((H).d.below b) D :=
  (c.tip_seal c.headL c.start c.subBoth
    (c.left_free.left (c.tree.base_sub c.seenL)) c.left_free.disj (notMem_empty _)
    (fun _ hi => c.no_lines hi)).certain (c.certain c.subBoth c.rigid)

theorem independent : Apart (H).d ((H).d.below b) (t.enter r.d k) D := by
  have n := (c.tip_apart ((Wood.enter_in c.seenR _).trans (c.area c.headR))).symm
  have d := c.apart c.right_free
  rw [Wood.remainder,union_assoc]
  exact n.union d

theorem carries_route (o : InEnd I.f r.d t k T) :
    Carries I.f (H).d b (T ∪ D) := by
  have lp := c.left.packed c.tree (c.tree.end_out c.actL) c.seenL (c.tree.base_end c.seenL)
  have rp := c.right.packed c.tree (c.tree.end_out c.actR) c.seenR o
  have s := c.subBoth
  have u := c.subBase
  have v0 := c.subIn o
  rw [Wood.remainder,show T ∪ ({tip} ∪ t.base h ∪ (P ∪ Q)) =
    insert tip ((t.base h ∪ P) ∪ (T ∪ Q)) by grind]
  exact c.carries (by grind) (lp.union rp)

theorem tip_cap (o : InEnd I.f r.d t k T)
    (e : Legal (H).d (H).A ((H).d.below b) (T ∪ D) m) : (ports (t.base h) m).card ≤ 1 := by
  have v0 := c.left_free.disj
  have v1 := c.tree.base_sub c.seenL
  have v2 : Disjoint (t.enter r.d h) T :=
    (c.pair.mono ((Wood.enter_in c.seenL _).trans (t.area_sub _ c.left.start)) (c.subK o)).disj
  have n : tip ∉ t.enter r.d h := fun g => c.no_tip (c.area c.headL (Wood.enter_in c.seenL _ g))
  apply c.cap c.headL e
  unfold Wood.remainder; grind

theorem term_cap (o : InEnd I.f r.d t k T)
    (e : Legal (H).d (H).A ((H).d.below b) (T ∪ D) m) : (ports T m).card ≤ 1 := by
  apply c.cap c.headR e
  have := o.sub
  have := c.independent.disj
  grind

theorem odd (o : InEnd I.f r.d t k T) (f : Firm r.d r.A (z.labels r) T x X) :
    (T ∪ D).card % 2 = 1 := by
  have u := c.closed.solid.loose (c.firm (c.subIn o) f).loose
    (c.independent.left o.sub).symm
  rw [union_comm]; exact u.odd

theorem finish (o : InEnd I.f r.d t k T) (f : Firm r.d r.A (z.labels r) T x X)
    (hx : x ∈ S) (m0 : x ∈ X) (endpoints : ∀ i ∈ T, i ∈ S → i ∈ X)
    (locate : ∀ m, Accept (H).d (H).A ((H).d.below b) (T ∪ D) S m → ports (T ∪ D) m ⊆ T) :
    Firm (H).d (H).A ((H).d.below b) (T ∪ D) x S := by
  have a0 := c.independent.left o.sub
  have u := c.firm (c.subIn o) f
  apply u.terminal c.closed a0 hx m0
  intro m e
  have sub := locate _ e
  obtain ⟨y,hy⟩ := e.odd (c.odd o f)
  have k0 := c.term_cap o e.toLegal
  have op := port_unique k0 (port_mono subset_union_left (sub hy) hy)
  have fm := u.force (m := m) ⟨e.toLegal.part a0,op.subset.trans
    (singleton_subset_iff.mpr (endpoints y (sub hy) (e.holes hy)))⟩
  have p1 := fun i (hi : i ∈ ports (T ∪ D) m) =>
    fm.subset (port_mono subset_union_left (sub hi) hi)
  have p2 := mem_singleton.mp (p1 y hy)
  exact ⟨Subset.antisymm (fun i hi => p1 i hi) (singleton_subset_iff.mpr (p2 ▸ hy)),fm⟩

theorem private_inlet (o : InEnd I.f r.d t k T) (f : Firm r.d r.A (z.labels r) T x {x}) :
    Firm (H).d (H).A ((H).d.below b) (T ∪ D) x {x} := by
  apply c.finish o f (mem_singleton_self _) (mem_singleton_self _) (fun _ _ => id)
  exact fun _ e => e.holes.trans (singleton_subset_iff.mpr f.mem)

end Turn
end LDMI
