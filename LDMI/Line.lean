import LDMI.Side

/-! A descending line starts with the exit of its head, then contains
both sides of each child. The terminal exit may be a private certificate.
No lists of recursive proof objects are stored in a search. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] {x y i j h k l b : V}
  {t : Wood V} {d : Dual V W} {J L U P R S T Q : Finset V}
set_option linter.unusedSectionVars false

def Wood.stepSet (t : Wood V) (h k : V) := t.takeOut h (t.par k) ∪ t.base k

def Wood.hull (t : Wood V) (d : Dual V W) (J : Finset V) := J.biUnion (t.area d)

theorem Wood.area_sub (t : Wood V) (d : Dual V W) (hk : k ∈ J) :
    t.area d k ⊆ t.hull d J := fun _ hi => mem_biUnion.mpr ⟨k,hk,hi⟩
theorem Wood.hull_sub (t : Wood V) (d : Dual V W) (hs : J ⊆ L) :
    t.hull d J ⊆ t.hull d L := biUnion_subset.mpr fun _ hi => t.area_sub d (hs hi)

inductive Line (t : Wood V) (l : V) (T : Finset V) : V → Finset V → Finset V → Prop
  | last (hl : l ∈ t.nodes) : Line t l T l {l} T
  | down {h k : V} {J P : Finset V} (child : k ∈ t.seen) (own : t.own (t.par k) = h)
      (fresh : h ∉ J) (tail : Line t l T k J P) :
      Line t l T h (insert h J) (t.stepSet h k ∪ P)

variable [Fintype V] [Field K] [Field W] [LinearOrder W] [IsStrictOrderedRing W]
  {I : Problem V K W} {r : State V K W} {z : Site V}

namespace Forest
variable (a : Forest I r z t)
include a

theorem par_node (hk : k ∈ t.seen) (e : t.own (t.par k) = h) : h ∈ t.nodes :=
  e ▸ a.reach (a.parent k hk).act
theorem par_key (hk : k ∈ t.seen) (e : t.own (t.par k) = h) : t.par k ∈ t.bucket h := by
  rw [← e]; exact a.key (a.parent k hk).act

theorem hull_sub (u : J ⊆ t.nodes) : t.hull r.d J ⊆ z.room r I.f :=
  biUnion_subset.mpr fun _ hi => a.node_in (u hi)

theorem hull_own (u : J ⊆ t.nodes) (hi : i ∈ t.hull r.d J) : t.own i ∈ J := by
  obtain ⟨k,hk,m⟩ := mem_biUnion.mp hi
  rw [a.owner (u hk) m]; exact hk

theorem exterior (u : J ⊆ t.nodes) (hh : h ∈ t.nodes) (n : h ∉ J) :
    Apart r.d (z.labels r) (t.area r.d h) (t.hull r.d J) := by
  apply Region.apart (a.area_region hh)
  exact disjoint_left.mpr fun i hi he =>
    n (by have g := a.hull_own u he; rwa [a.owner hh hi] at g)

theorem separate (u : J ⊆ t.nodes) (v : L ⊆ t.nodes) (e : Disjoint J L) :
    Apart r.d (z.labels r) (t.hull r.d J) (t.hull r.d L) := by
  refine ⟨disjoint_left.mpr fun _ hi hj =>
    disjoint_left.mp e (a.hull_own u hi) (a.hull_own v hj),?_⟩
  intro h hh
  by_cases p : Disjoint (t.hull r.d J) (r.d.inside h)
  · exact .inl p
  obtain ⟨i,hi,he⟩ := not_disjoint_iff.mp p
  obtain ⟨k,hk,m⟩ := mem_biUnion.mp hi
  exact .inr (((a.exterior v (u hk) (disjoint_left.mp e hk)).cuts h hh).resolve_left
    (fun q => disjoint_left.mp q m he))

theorem step (hk : k ∈ t.seen) (e : t.own (t.par k) = h) :
    Apart r.d (z.labels r) (t.takeOut h (t.par k)) (t.base k) := by
  have nh := a.par_node hk e
  have key := a.par_key hk e
  have n : h ≠ k := by rintro rfl; exact a.par_out hk (a.bucket_in nh key)
  exact ((Region.apart (a.area_region nh) (a.disjoint nh (t.seen_node hk) n))).mono
    ((a.out_sub nh key).trans (t.exit_in ..)) (a.base_area hk)

end Forest

namespace Line
variable (p : Line t l T h J P)
include p

theorem start : h ∈ J := by cases p <;> simp
theorem finish : l ∈ J := by
  induction p with
  | last => simp
  | down _ _ _ _ ih => exact mem_insert_of_mem ih

theorem children : ∀ k ∈ J, k ≠ h → k ∈ t.seen := by
  induction p with
  | last => simp
  | @down h k J P c e n tail ih =>
    intro i hi ne
    by_cases u : i = k
    · subst i; exact c
    exact ih i ((mem_insert.mp hi).resolve_left ne) u

theorem full (s : h ∈ t.seen) : J ⊆ t.seen := by
  intro i hi; by_cases eq : i = h
  · subst i; exact s
  exact p.children i hi eq

theorem has_terminal : T ⊆ P := by
  induction p with
  | last => exact Subset.refl _
  | down _ _ _ _ ih => exact ih.trans subset_union_right

variable (a : Forest I r z t)
include a

theorem nodes : J ⊆ t.nodes := by
  induction p with
  | last hl => exact singleton_subset_iff.mpr hl
  | down c e _ _ ih => exact insert_subset (a.par_node c e) ih

theorem root : h ∈ t.nodes := p.nodes a p.start
theorem end_node : l ∈ t.nodes := p.nodes a p.finish

theorem rise (hs : h ∈ t.seen) (hk : k ∈ J) (n : k ≠ h) : t.lt (t.par h) (t.par k) := by
  induction p generalizing k with
  | last => simp_all
  | @down h i J P c e ne tail ih =>
    have v := (a.parent _ hs).before _ (a.par_key c e)
    by_cases eq : k = i
    · subst k; exact v
    have m := (mem_insert.mp hk).resolve_left n
    exact a.ord.trans _ (a.parent _ hs).act _ (a.parent _ c).act _
      (a.parent _ (tail.full c m)).act v (ih c m eq)

theorem bound (hs : h ∈ t.seen) (hi : i ∈ t.bucket l) : t.lt (t.par h) i := by
  have v := (a.parent _ (p.full hs p.finish)).before _ hi
  by_cases eq : l = h
  · subst l; exact v
  exact a.ord.trans _ (a.parent _ hs).act _ (a.parent _ (p.full hs p.finish)).act _
    (a.active (p.end_node a) hi) (p.rise a hs p.finish eq) v

theorem sub (o : OutEnd I.f r.d t l T) : P ⊆ t.hull r.d J := by
  induction p with
  | last => exact (o.sub.trans (t.exit_in ..)).trans (t.area_sub _ (mem_singleton_self _))
  | @down h k J P c e n tail ih =>
    have sub := t.hull_sub r.d (subset_insert h J)
    have u := t.area_sub r.d tail.start
    have f := a.out_sub (a.par_node c e) (a.par_key c e)
    exact union_subset (union_subset
      ((f.trans (t.exit_in ..)).trans (t.area_sub _ (mem_insert_self ..)))
      (((a.base_area c).trans u).trans sub)) (ih.trans sub)

theorem room (o : OutEnd I.f r.d t l T) : P ⊆ z.room r I.f :=
  (p.sub a o).trans (a.hull_sub (p.nodes a))

theorem head (o : OutEnd I.f r.d t l T) (hi : i ∈ P) (he : i ∈ t.area r.d h) :
    i ∈ t.exit r.d h := by
  cases p with
  | last => exact o.sub hi
  | @down h k J P c e n tail =>
    have m := (a.exterior (tail.nodes a) (a.par_node c e) n).inl he
    rcases mem_union.mp hi with u|u
    · rcases mem_union.mp u with u|u
      · exact a.out_sub (a.par_node c e) (a.par_key c e) u
      exact False.elim (m (t.area_sub r.d tail.start (a.base_area c u)))
    exact False.elim (m (tail.sub a o u))

theorem entrance (o : OutEnd I.f r.d t l T) (s : h ∈ t.seen) :
    Apart r.d (z.labels r) (t.enter r.d h) P := by
  apply Region.apart (a.enter_region s)
  exact disjoint_left.mpr fun _ hi he =>
    disjoint_left.mp (a.parts s) hi (p.head a o he (Wood.enter_in s _ hi))

theorem before (o : OutEnd I.f r.d t l T) (s : h ∈ t.seen)
    (e : t.own (t.par h) = k) (n : k ∉ J) : Apart r.d (z.labels r) (t.stepSet k h) P :=
  (((a.exterior (p.nodes a) (a.par_node s e) n).mono
    ((a.out_sub (a.par_node s e) (a.par_key s e)).trans (t.exit_in ..))
    (p.sub a o))).join ((p.entrance a o s).left (a.base_sub s))

theorem packed (o : OutEnd I.f r.d t l T) (s : h ∈ t.seen) (g : InEnd I.f r.d t h Q) :
    Packed I.f r.d (z.labels r) (Q ∪ P) := by
  induction p generalizing Q with
  | last => exact a.block s g o
  | @down h k J P c e n tail ih =>
    have u := a.block s g (a.out_end (a.par_key c e))
    rw [Wood.stepSet,← union_assoc,← union_assoc,union_assoc (Q ∪ _)]
    exact u.union (ih c (a.base_end c))

theorem rooted (o : OutEnd I.f r.d t l T) (s : h ∈ t.roots) :
    ∃ Q, Packed I.f r.d (z.labels r) Q ∧ Q ⊆ z.core r I.f ∧ P = insert h Q := by
  have u := a.root_free s
  have n : h ∉ t.fwd := fun e => u (Wood.mem_fwd.mp e).1
  cases p with
  | last =>
    simp [OutEnd,n] at o
    exact ⟨∅,Packed.empty ..,empty_subset _,o⟩
  | @down h k J P c e ne tail =>
    have q := tail.packed a o c (a.base_end c)
    refine ⟨t.base k ∪ P,q,?_,?_⟩
    · have e1 : t.hull r.d J ⊆ z.core r I.f := by
        apply biUnion_subset.mpr
        intro i hi
        have g := tail.full c hi
        rw [Wood.area_seen g]; exact a.inside_core (a.label g)
      exact (union_subset ((a.base_area c).trans (t.area_sub _ tail.start)) (tail.sub a o)).trans e1
    · simp [Wood.stepSet,Wood.takeOut,Wood.single n,Menu.point]
end Line
end LDMI
