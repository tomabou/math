import LDMI.Seal

/-! Restriction to a side of a block. Every target cut is wholly in a
single side. At an inlet a single crossing saturates the available ports. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j g k b h : V} {t : Wood V} {m : V → V}
  {d : Dual V W} {A : Mat V K} {J P Q S L : Finset V} {f : Frame V}
set_option linter.unusedSectionVars false

structure Packed (f : Frame V) (d : Dual V W) (J P : Finset V) : Prop where
  paired : Paired f.mate P
  covers : ∀ k ∈ J, (P ∩ d.inside k).Nonempty → k ∈ P

theorem Packed.union (a : Packed f d J P) (b : Packed f d J Q) : Packed f d J (P ∪ Q) := by
  refine ⟨a.paired.union b.paired,?_⟩
  rintro k hk ⟨i,hi⟩
  obtain ⟨e,m⟩ := mem_inter.mp hi
  rcases mem_union.mp e with h|h
  · exact mem_union_left _ (a.covers _ hk ⟨_,mem_inter.mpr ⟨h,m⟩⟩)
  exact mem_union_right _ (b.covers _ hk ⟨_,mem_inter.mpr ⟨h,m⟩⟩)

theorem Packed.empty (f : Frame V) (d : Dual V W) (J : Finset V) :
    Packed f d J ∅ := ⟨Paired.empty _,by simp⟩

namespace Wood
def takeOut (t : Wood V) (k x : V) := (t.output k).path x
def takeIn (t : Wood V) (k x : V) := (t.input k).path x
def base (t : Wood V) (k : V) := t.takeIn k (t.ent k)
end Wood

def OutEnd (f : Frame V) (d : Dual V W) (t : Wood V) (k : V) (P : Finset V) :=
  if k ∈ t.fwd then Carries f d k P else P = {k}

def InEnd (f : Frame V) (d : Dual V W) (t : Wood V) (k : V) (P : Finset V) :=
  if k ∈ t.rev then Carries f d k P else P = {k}

theorem OutEnd.sub (e : OutEnd f d t k P) : P ⊆ t.exit d k := by
  unfold OutEnd at e
  unfold Wood.exit
  split
  · rw [if_pos ‹_›] at e; exact e.sub
  rw [if_neg ‹_›] at e
  exact e.subset

theorem InEnd.sub (e : InEnd f d t k P) : P ⊆ t.enter d k := by
  unfold InEnd at e
  unfold Wood.enter
  split
  · rw [if_pos ‹_›] at e; exact e.sub
  rw [if_neg ‹_›] at e
  exact e.subset

namespace Focus
variable (a : Focus I r z)
include a

theorem trich (hk : k ∈ z.top r) (hh : h ∈ z.labels r) :
    h = k ∨ h ∈ r.d.below k ∨ Disjoint (r.d.bag k) (r.d.bag h) := by
  by_cases eq : h = k
  · exact .inl eq
  by_cases u : h ∈ r.d.inside k
  · exact .inr (.inl (Dual.mem_below.mpr ⟨z.label_sub _ hh,u⟩))
  exact .inr (.inr (a.lam.disjoint (z.top_cut _ hk) (z.label_sub _ hh) eq u
    ((Site.mem_top.mp hk).2 h hh)))

theorem no_bud (hk : k ∈ z.top r) : Region r.d (z.labels r) {k} := by
  intro h hh
  right
  exact disjoint_singleton_left.mpr ((Site.mem_top.mp hk).2 h hh)

theorem top_region (hk : k ∈ z.top r) : Region r.d (z.labels r) (r.d.inside k) := by
  intro h hh
  rcases a.trich hk hh with e|e|e
  · subst h; exact Or.inl (Subset.refl _)
  · obtain ⟨m,n⟩ := Dual.mem_below.mp e
    exact Or.inl (a.lam.strict (z.top_cut _ hk) m n).1
  exact Or.inr (e.mono (r.d.under k) (r.d.under h))

theorem augment_firm (hk : k ∈ z.top r) (c : Carries I.f r.d k P)
    (p : Firm r.d r.A (r.d.below k) P x S) :
    Firm r.d r.A (z.labels r) P x S := by
  obtain ⟨m,g⟩ := p
  refine ⟨m,⟨g.mem,g.hole,g.pm,?_⟩,?_⟩
  · intro h hh ne
    rcases a.trich hk hh with e|e|e
    · subst h
      change (ports (P ∩ _) m).card = 1
      rw [inter_eq_left.mpr c.sub]
      exact (congrArg Finset.card g.ports_eq).trans (card_singleton _)
    · exact g.sharp h e ne
    · exact False.elim (ne.ne_empty (disjoint_iff_inter_eq_empty.mp
        (e.mono (c.sub.trans (r.d.under k)) (r.d.under h))))
  · intro n legal hn
    exact g.force n ⟨legal.partialM,fun _ h =>
      legal.cap _ (a.below (z.top_sub _ hk) h)⟩ hn

theorem packed (hk : k ∈ z.top r) (c : Carries I.f r.d k P) :
    Packed I.f r.d (z.labels r) (insert k P) := by
  refine ⟨c.paired,?_⟩
  rintro h hh ⟨i,hi⟩
  obtain ⟨m,n⟩ := mem_inter.mp hi
  have mi : i ∈ P := (mem_insert.mp m).resolve_left (fun e =>
    (Site.mem_top.mp hk).2 h hh (e ▸ n))
  rcases a.trich hk hh with e|e|e
  · exact mem_insert.mpr (.inl e)
  · exact mem_insert_of_mem (c.covers h e ⟨i,mem_inter.mpr ⟨mi,n⟩⟩)
  exact False.elim (disjoint_left.mp e (r.d.under k (c.sub mi)) (r.d.under h n))
end Focus

namespace Forest
variable (a : Forest I r z t)
include a

theorem area_region (hk : k ∈ t.nodes) : Region r.d (z.labels r) (t.area r.d k) := by
  intro h hh
  by_cases s : k ∈ t.seen
  · rw [Wood.area_seen s]
    rcases a.toFocus.trich (a.seen s) hh with e|e|e
    · subst h; exact .inl (r.d.under _)
    · obtain ⟨m,n⟩ := Dual.mem_below.mp e
      exact .inl ((a.lam.strict (a.cut s) m n).1.trans (r.d.under k))
    exact .inr (e.mono_right (r.d.under h))
  · rw [Wood.area_root s]
    have g := a.as_root hk s
    rw [a.roots_eq] at g
    exact .inr (disjoint_singleton_left.mpr fun e => a.toFocus.no_root hh g (r.d.under h e))

theorem enter_region (hk : k ∈ t.seen) : Region r.d (z.labels r) (t.enter r.d k) := by
  unfold Wood.enter
  split
  · exact a.toFocus.top_region (a.seen hk)
  · exact a.toFocus.no_bud (a.seen hk)

theorem out_sub (_hk : k ∈ t.nodes) (hx : x ∈ t.bucket k) :
    t.takeOut k x ⊆ t.exit r.d k := by
  by_cases e : k ∈ t.fwd
  · rw [Wood.bucket_fwd e] at hx
    rw [Wood.takeOut,Wood.tip e,Wood.exit,if_pos e]
    exact ((a.ready (Wood.mem_fwd.mp e).1).route _ hx).1.sub
  rw [Wood.takeOut,Wood.single e,Wood.exit,if_neg e]
  exact Subset.refl _

theorem in_sub (hk : k ∈ t.seen) (hx : x ∈ t.inlet k) :
    t.takeIn k x ⊆ t.enter r.d k := by
  by_cases e : k ∈ t.rev
  · rw [Wood.inlet_rev e] at hx
    rw [Wood.takeIn,Wood.heads e,Wood.enter,if_pos e]
    exact ((a.ready hk).route _ hx).1.sub
  rw [Wood.takeIn,Wood.stem e,Wood.enter,if_neg e]
  exact Subset.refl _

theorem out_firm (_hk : k ∈ t.nodes) (hx : x ∈ t.bucket k) :
    Firm r.d r.A (z.labels r) (t.takeOut k x) x ((t.output k).suffix x) := by
  by_cases e : k ∈ t.fwd
  · rw [Wood.bucket_fwd e] at hx
    rw [Wood.takeOut,Wood.tip e]
    have he := (Wood.mem_fwd.mp e).1
    obtain ⟨c,m,n⟩ := (a.ready he).route _ hx
    exact a.toFocus.augment_firm (a.seen he) c ⟨m,n⟩
  rw [Wood.bucket_single e,mem_singleton] at hx
  subst x
  rw [Wood.takeOut,Wood.single e]
  exact Firm.point _ _ _ _ _

theorem in_firm (hk : k ∈ t.seen) (hx : x ∈ t.inlet k) :
    Firm r.d r.A (z.labels r) (t.takeIn k x) x ((t.input k).suffix x) := by
  by_cases e : k ∈ t.rev
  · rw [Wood.inlet_rev e] at hx
    rw [Wood.takeIn,Wood.heads e]
    obtain ⟨c,m,n⟩ := (a.ready hk).route _ hx
    exact a.toFocus.augment_firm (a.seen hk) c ⟨m,n⟩
  rw [Wood.inlet_single e,mem_singleton] at hx
  subst x
  rw [Wood.takeIn,Wood.stem e]
  exact Firm.point _ _ _ _ _

theorem base_sub (hk : k ∈ t.seen) : t.base k ⊆ t.enter r.d k :=
  a.in_sub hk (a.parent _ hk).entry
theorem base_area (hk : k ∈ t.seen) : t.base k ⊆ t.area r.d k :=
  (a.base_sub hk).trans (Wood.enter_in hk _)
theorem base_firm (hk : k ∈ t.seen) :
    Firm r.d r.A (z.labels r) (t.base k) (t.ent k) ((t.input k).suffix (t.ent k)) :=
  a.in_firm hk (a.parent _ hk).entry

theorem inlet_cap (hk : k ∈ t.seen) (h : Legal r.d r.A (z.labels r) S m)
    (e : P = S ∩ t.enter r.d k) : (ports P m).card ≤ 1 := by
  rw [e,Wood.enter]
  split
  · rename_i hv
    exact h.cap k (a.label hk) (a.pos_rev hv)
  exact card_le_one.mpr fun _ hi _ hj => by have := ports_subset hi; have := ports_subset hj; grind

theorem out_end (hx : x ∈ t.bucket k) : OutEnd I.f r.d t k (t.takeOut k x) := by
  unfold OutEnd Wood.takeOut
  split
  · rename_i e
    rw [Wood.bucket_fwd e] at hx
    rw [Wood.tip e]
    exact ((a.ready (Wood.mem_fwd.mp e).1).route _ hx).1
  rw [Wood.single ‹_›]; rfl

theorem in_end (hx : x ∈ t.inlet k) : InEnd I.f r.d t k (t.takeIn k x) := by
  unfold InEnd Wood.takeIn
  split
  · rename_i e
    rw [Wood.inlet_rev e] at hx
    rw [Wood.heads e]
    exact ((a.ready (a.rev e)).route _ hx).1
  rw [Wood.stem ‹_›]; rfl

theorem base_end (hk : k ∈ t.seen) : InEnd I.f r.d t k (t.base k) :=
  a.in_end (a.parent _ hk).entry

theorem block (hk : k ∈ t.seen) (i : InEnd I.f r.d t k P) (o : OutEnd I.f r.d t k Q) :
    Packed I.f r.d (z.labels r) (P ∪ Q) := by
  by_cases n : k ∈ t.rev
  · simp [InEnd,n] at i
    simp [OutEnd,n] at o
    rw [o,union_singleton]
    exact a.toFocus.packed (a.seen hk) i
  simp [InEnd,n] at i
  simp [OutEnd,hk,n] at o
  rw [i,singleton_union]
  exact a.toFocus.packed (a.seen hk) o

theorem fixed (hk : k ∈ t.seen) (hi : i ∈ r.d.reals I.f k) :
    ∃ x ∈ ({i,I.f.mate i} : Finset V), ∃ P, Carries I.f r.d k P ∧
      Firm r.d r.A (z.labels r) P x {x} := by
  obtain ⟨x,hx,⟨u,m⟩,h,g⟩ := (a.ready hk).fixed _ hi
  exact ⟨x,hx,u,h,a.toFocus.augment_firm (a.seen hk) h ⟨m,g⟩⟩

end Forest
end LDMI
