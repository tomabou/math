import LDMI.Boost

/-! Structure of the blocks contracted at a contact. The first selected
block is called a. The only possible tie of parent points is between the
two heads, one of which is a. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j k h a b u v : V} {t : Wood V}
  {J P Q S L : Finset V}
set_option linter.unusedSectionVars false

def Wood.both (t : Wood V) (u v : V) :=
  t.arc (t.branch u v) ∪ t.arc (t.branch v u)

def Dual.group (d : Dual V W) (J : Finset V) := J.biUnion d.bag

def Wood.combine (t : Wood V) (r : State V K W) (z : Site V) (f : Frame V) (J : Finset V)
    (a b : V) := r.wrap f (z.sky r) (r.d.group J) b (t.par a) (t.ent a)

structure Gather (I : Problem V K W) (r : State V K W) (z : Site V) (t : Wood V)
    (J : Finset V) (a b : V) : Prop where
  tree : Forest I r z t
  bank : b ∈ I.f.bank \ r.d.cuts
  sub : J ⊆ t.seen
  many : 1 < J.card
  head : a ∈ J
  early : ∀ k ∈ J, t.par a = t.par k ∨ t.lt (t.par a) (t.par k)
  ties : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → t.par i = t.par j → i = a ∨ j = a

namespace Trail
variable (p : Trail t h x P) (f : Forest I r z t)
include p f

theorem deeper (s : t.own h ∈ t.seen) (hk : k ∈ t.arc P) (n : k ≠ t.own h) :
    t.lt (t.up h) (t.par k) :=
  (p.arm f).rise f s hk n

theorem up_inj (s : t.own h ∈ t.seen) :
    ∀ y ∈ P, ∀ w ∈ P, t.up y = t.up w → y = w := by
  induction p with
  | one => intros; grind
  | @add x S hx hs prev ih =>
    intro y hy w hw he
    have notEarlier : ∀ i ∈ S, t.up i ≠ t.up x := by
      intro i hi eq
      have hv := f.earlier (prev.act hi) (prev.seen f s (t.arc_mem hi))
      rw [eq] at hv
      by_cases ie : i = t.up x
      · subst i; exact f.ord.irrefl _ prev.right hv
      exact f.ord.asymm prev.right (prev.act hi) hv (prev.last f hi ie)
    rw [mem_insert] at hy hw
    rcases hy with m|m <;> rcases hw with n|n
    · exact m.trans n.symm
    · subst y; exact False.elim (notEarlier _ n he.symm)
    · subst w; exact False.elim (notEarlier _ m he)
    · exact ih _ m _ n he

theorem same_parent (s : t.own h ∈ t.seen) (hi : i ∈ t.arc P) (hj : j ∈ t.arc P)
    (e : t.par i = t.par j) : i = j := by
  obtain ⟨u,hu,eu⟩ := mem_image.mp hi
  obtain ⟨v,hv,ev⟩ := mem_image.mp hj
  subst i j
  exact congrArg _ (p.up_inj f s u hu v hv e)
end Trail

namespace Fork
variable (p : Fork t u v h k) (f : Forest I r z t)
include p f

theorem heads (s : t.own h ∈ t.seen) :
    t.own k ∈ t.seen ∧ t.up h = t.up k ∧ t.up h ∈ t.orbit u ∩ t.orbit v := by
  rcases p.start with e|e
  · exact False.elim (f.root_free e.1 (by rwa [f.root_own e.1] at s))
  exact e.2

theorem tie (s : t.own h ∈ t.seen) (hi : i ∈ t.arc (t.branch u v))
    (hj : j ∈ t.arc (t.branch v u)) (e : t.par i = t.par j) :
    i = t.own h ∧ j = t.own k := by
  have m := p.heads f s
  have b : i = t.own h := by
    by_contra n
    obtain ⟨x,hx,eq⟩ := mem_image.mp hi
    subst i
    have u1 := (p.left.pred hx (fun g => n (congrArg t.own g))).2
    change t.up x = t.par j at e
    rw [e] at u1
    obtain ⟨y,hy,eq⟩ := mem_image.mp hj
    subst j
    by_cases g : y = k
    · subst y
      have u0 : t.par (t.own k) ∈ t.orbit v := by
        change t.up k ∈ _; rw [← m.2.1]; exact (mem_inter.mp m.2.2).2
      exact (mem_sdiff.mp u1).2 u0
    exact disjoint_left.mp p.disjoint u1 (p.right.pred hy g).2
  refine ⟨b,?_⟩
  apply p.right.same_parent f m.1 hj (t.arc_mem p.right.start)
  rw [← e,b]; exact m.2.1

theorem gather (c : Contact r t u v) (s : t.own h ∈ t.seen) (free : b ∈ I.f.bank \ r.d.cuts) :
    Gather I r z t (t.both u v) (t.own h) b := by
  have m := p.heads f s
  refine ⟨f,free,union_subset (p.left.seen f s) (p.right.seen f m.1),?_,
    mem_union_left _ (t.arc_mem p.left.start),?_,?_⟩
  · have l : t.own u ∈ t.both u v := mem_union_left _ (t.arc_mem p.left.finish)
    have r : t.own v ∈ t.both u v := mem_union_right _ (t.arc_mem p.right.finish)
    exact lt_of_not_ge (fun e => c.other (card_le_one.mp e _ l _ r))
  · intro i hi
    rcases mem_union.mp hi with g|g
    · by_cases n : i = t.own h
      · subst i; exact .inl rfl
      exact .inr (p.left.deeper f s g n)
    change t.up h = _ ∨ t.lt (t.up h) _
    rw [m.2.1]
    by_cases n : i = t.own k
    · subst i; exact .inl rfl
    exact .inr (p.right.deeper f m.1 g n)
  · intro i hi j hj ne e
    rcases mem_union.mp hi with l|l <;> rcases mem_union.mp hj with q|q
    · exact False.elim (ne (p.left.same_parent f s l q e))
    · exact .inl (p.tie f s l q e).1
    · exact .inr (p.tie f s q l e.symm).1
    · exact False.elim (ne (p.right.same_parent f m.1 l q e))

end Fork

namespace Wood
def entries (t : Wood V) (J : Finset V) := J.biUnion t.inlet
def exits (t : Wood V) (J : Finset V) := J.biUnion t.bucket
def newKeys (t : Wood V) (J : Finset V) (a : V) :=
  (t.exits J ∪ t.entries J).erase (t.ent a)
end Wood

namespace Gather
variable (w : Gather I r z t J a b)
include w
local notation "U" => r.d.group J
local notation "H" => t.combine r z I.f J a b
local notation "p" => t.par a
local notation "g" => t.ent a

theorem nodes : J ⊆ t.nodes := w.sub.trans t.seen_node
theorem top : J ⊆ z.top r := w.sub.trans w.tree.seen
theorem label : J ⊆ z.labels r := w.top.trans (z.top_sub r)

theorem hull : t.hull r.d J = U := by
  apply biUnion_congr rfl
  exact fun _ h => Wood.area_seen (w.sub h) _

theorem group_sub (l : L ⊆ J) : t.hull r.d L ⊆ U := by rw [← w.hull]; exact t.hull_sub _ l

theorem bag (hk : k ∈ J) : r.d.bag k ⊆ U := fun _ h => mem_biUnion.mpr ⟨k,hk,h⟩

theorem area (hk : k ∈ J) : t.area r.d k ⊆ U := by rw [Wood.area_seen (w.sub hk)]; exact w.bag hk
theorem own (hi : i ∈ U) : t.own i ∈ J := by
  rw [← w.hull] at hi; exact w.tree.hull_own w.nodes hi
theorem home (hi : i ∈ U) : i ∈ t.area r.d (t.own i) := by
  rw [← w.hull] at hi
  obtain ⟨k,hk,m⟩ := mem_biUnion.mp hi
  rw [w.tree.owner (w.nodes hk) m]; exact m

theorem pa : p ∈ t.active := (w.tree.parent _ (w.sub w.head)).act
theorem entry : g ∈ t.inlet a := (w.tree.parent _ (w.sub w.head)).entry
theorem part : g ∈ U := w.area w.head (w.tree.inlet_in (w.sub w.head) w.entry)

theorem earlier (hk : k ∈ J) (hy : y ∈ t.active) (e : t.lt y p) : t.lt y (t.par k) := by
  rcases w.early _ hk with m|m
  · rwa [← m]
  exact w.tree.ord.trans _ hy _ w.pa _ (w.tree.parent _ (w.sub hk)).act e m

theorem later (hk : k ∈ J) (hi : i ∈ t.bucket k) : t.lt p i := by
  have u := w.tree.parent _ (w.sub hk)
  have e := u.before _ hi
  rcases w.early _ hk with m|m
  · rwa [m]
  exact w.tree.ord.trans _ w.pa _ u.act _ (w.tree.active (w.nodes hk) hi) m e

theorem out : p ∉ U := by
  intro e
  exact w.tree.ord.irrefl _ w.pa (w.later (w.own e) (w.tree.key w.pa))

theorem ins : Insert I r z U b p g :=
  ⟨⟨w.tree.toOrdinary,w.tree.group_seat w.top ⟨a,w.head⟩,(mem_sdiff.mp w.bank).1,
    (mem_sdiff.mp w.bank).2,w.tree.active_live w.pa,w.out,w.part,
    (w.tree.parent _ (w.sub w.head)).edge⟩,w.tree.opened⟩

theorem rich : Rich I.f (H).d b := w.ins.group_rich rfl w.top w.many

theorem full (hk : k ∈ z.top r) : k ∈ U ↔ k ∈ J := by
  refine ⟨?_,fun e => w.bag e (r.d.center _)⟩
  intro e
  have g0 := w.own e
  have u := w.top g0
  by_contra n
  have ne : k ≠ t.own k := fun m => n (m.symm ▸ g0)
  have v := w.home e
  rw [Wood.area_seen (w.sub g0)] at v
  exact disjoint_left.mp (w.tree.top_disj hk u ne) (r.d.center k) v

theorem noearly (hy : y ∈ t.active) (e : t.lt y p) (hi : i ∈ U) : ¬r.d.Tight r.A y i :=
  (w.tree.parent _ (w.sub (w.own hi))).earlier _ hy (w.earlier (w.own hi) hy e) _ (w.home hi)

theorem noexit (hk : k ∈ J) (hi : i ∈ t.exit r.d k) : ¬r.d.Tight r.A p i := by
  have g0 := w.tree.parent _ (w.sub hk)
  rcases w.early k hk with e|e
  · rw [e]; exact g0.noexit _ hi
  exact g0.earlier _ w.pa e _ (t.exit_in _ _ hi)

theorem inlet (hk : k ∈ J) (hi : i ∈ t.inlet k) : i ∈ t.entries J :=
  mem_biUnion.mpr ⟨k,hk,hi⟩
theorem bucket (hk : k ∈ J) (hi : i ∈ t.bucket k) : i ∈ t.exits J :=
  mem_biUnion.mpr ⟨k,hk,hi⟩

theorem inputs (hi : i ∈ t.entries J) : t.own i ∈ J ∧ i ∈ t.inlet (t.own i) := by
  obtain ⟨k,hk,m⟩ := mem_biUnion.mp hi
  rw [w.tree.own_inlet (w.sub hk) m]
  exact ⟨hk,m⟩

theorem outputs (hi : i ∈ t.exits J) : t.own i ∈ J ∧ i ∈ t.bucket (t.own i) := by
  obtain ⟨k,hk,m⟩ := mem_biUnion.mp hi
  rw [w.tree.own_bucket (w.nodes hk) m]
  exact ⟨hk,m⟩

theorem input_sub : t.entries J ⊆ U :=
  biUnion_subset.mpr fun _ hk => (w.tree.inlet_in (w.sub hk)).trans (w.area hk)
theorem output_sub : t.exits J ⊆ U :=
  biUnion_subset.mpr fun _ hk => (w.tree.bucket_in (w.nodes hk)).trans (w.area hk)

theorem keys : t.newKeys J a ⊆ U := (erase_subset ..).trans (union_subset w.output_sub w.input_sub)
theorem idle (hi : i ∈ t.entries J) : i ∉ t.active :=
  w.tree.entry_not (w.sub (w.inputs hi).1) (w.tree.inlet (w.sub (w.inputs hi).1) (w.inputs hi).2)
theorem active (hi : i ∈ t.exits J) : i ∈ t.active :=
  w.tree.active (w.nodes (w.outputs hi).1) (w.outputs hi).2
theorem active_mem (hi : i ∈ t.active) (m : i ∈ U) : i ∈ t.newKeys J a := by
  have n := w.idle (w.inlet w.head w.entry)
  exact mem_erase.mpr ⟨fun e => n (e ▸ hi),mem_union_left _ (w.bucket (w.own m) (w.tree.key hi))⟩

theorem real_key (hk : k ∈ J) : ∃ i ∈ (t.guide k).keys, i ∈ I.f.real ∧ t.own i = k := by
  obtain ⟨i,hi⟩ := (w.tree.ready (w.sub hk)).real
  obtain ⟨u,e⟩ := mem_inter.mp hi
  have m := r.d.under k ((w.tree.ready (w.sub hk)).keys u)
  exact ⟨i,u,e,w.tree.owner (w.nodes hk) (by rw [Wood.area_seen (w.sub hk)]; exact m)⟩

theorem real : (t.newKeys J a ∩ I.f.real).Nonempty := by
  have ex : ∃ k ∈ J, k ≠ a := by
    by_contra! n
    exact w.many.not_ge (card_le_one.mpr (fun i hi j hj => (n _ hi).trans (n _ hj).symm))
  obtain ⟨k,hk,n⟩ := ex
  obtain ⟨i,hi,m,e⟩ := w.real_key hk
  have n1 : i ≠ g := fun v => n (e.symm.trans
    ((congrArg t.own v).trans (w.tree.own_inlet (w.sub w.head) w.entry)))
  refine ⟨i,mem_inter.mpr ⟨mem_erase.mpr ⟨n1,?_⟩,m⟩⟩
  by_cases s : k ∈ t.rev
  · exact mem_union_right _ (w.inlet hk (by rw [Wood.inlet_rev s]; exact hi))
  exact mem_union_left _ (w.bucket hk (by rw [Wood.bucket_fwd (Wood.mem_fwd.mpr ⟨w.sub hk,s⟩)]; exact hi))
end Gather
end LDMI
