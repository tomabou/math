import LDMI.Peel

/-! Contacts, lexicographic priority, and the two terminal exits. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j g k h l p u v : V} {t : Wood V} {m : V → V}
  {J P Q S L R T U : Finset V}
set_option linter.unusedSectionVars false

structure Contact (r : State V K W) (t : Wood V) (x y : V) : Prop where
  left : x ∈ t.active
  right : y ∈ t.active
  other : t.own x ≠ t.own y
  edge : r.d.Tight r.A x y

structure Meet (r : State V K W) (t : Wood V) (u v : V) : Prop extends Contact r t u v where
  order : t.lt u v
  first : ∀ x y, Contact r t x y → ¬t.lt x u
  second : ∀ y, Contact r t u y → ¬t.lt y v

def Wood.last (t : Wood V) (x : V) := t.takeOut (t.own x) x
abbrev Arm (t : Wood V) (x h : V) (J P : Finset V) := Line t (t.own x) (t.last x) h J P

theorem Contact.symm (c : Contact r t x y) (a : Alt r.A) : Contact r t y x :=
  ⟨c.right,c.left,c.other.symm,r.d.flip a c.edge⟩

namespace Forest
variable (a : Forest I r z t)
include a
theorem end_out (hx : x ∈ t.active) : OutEnd I.f r.d t (t.own x) (t.last x) :=
  a.out_end (a.key hx)

theorem last_firm (hx : x ∈ t.active) :
    Firm r.d r.A (z.labels r) (t.last x) x ((t.output (t.own x)).suffix x) :=
  a.out_firm (a.reach hx) (a.key hx)

theorem last_private (hx : x ∈ t.active) :
    Firm r.d r.A (z.labels r) (t.last x) x {x} :=
  (a.last_firm hx).narrow (singleton_subset_iff.mpr
    (Menu.self (a.out_order (a.reach hx)) (a.key hx)))

theorem last_area (hx : x ∈ t.active) : t.last x ⊆ t.area r.d (t.own x) :=
  (a.end_out hx).sub.trans (t.exit_in ..)

theorem suffix (hx : x ∈ t.active) (hi : i ∈ t.bucket (t.own x)) :
    i ∈ (t.output (t.own x)).suffix x ↔ ¬ t.lt i x := by
  rw [Menu.mem_suffix,← (a.loc _ (a.reach hx)).order i hi x (a.key hx)]
  exact and_iff_right hi

theorem exits_contact (hk : k ∈ t.nodes) (hh : h ∈ t.nodes) (e : k ≠ h)
    (hi : i ∈ t.exit r.d k) (hj : j ∈ t.exit r.d h) (u : r.d.Tight r.A i j) :
    i ∈ t.bucket k ∧ j ∈ t.bucket h ∧ Contact r t i j := by
  have p := t.exit_in _ _ hi
  have q := t.exit_in _ _ hj
  have dis := a.disjoint hk hh e
  have l := a.out_key hk hi (a.live hh q) (disjoint_right.mp dis q) u.1
  have m := a.out_key hh hj (a.live hk p) (disjoint_left.mp dis p) (a.alt.flip u.1)
  exact ⟨l,m,a.active hk l,a.active hh m,by rw [a.owner hk p,a.owner hh q]; exact e,u⟩
end Forest

namespace Meet
variable (c : Meet r t u v)
include c

theorem point (e : x ∈ ({u,v} : Finset V)) : x ∈ t.active := by
  have := c.left; have := c.right; grind

variable (a : Forest I r z t)
include a

theorem limit (e : x ∈ ({u,v} : Finset V)) (m : t.own x ∈ t.seen) :
    t.lt (t.par (t.own x)) u := by
  rw [mem_insert,mem_singleton] at e
  rcases e with eq|eq
  · subst x; exact a.earlier c.left m
  · subst x; exact a.inhospitable m c.left (a.at_exit c.right) c.edge

theorem prior (e : x ∈ ({u,v} : Finset V)) (p : Arm t x k J P) (s : k ∈ t.seen) :
    t.lt (t.par k) u := by
  have g := p.full s p.finish
  have m := c.limit a e g
  by_cases eq : t.own x = k
  · rwa [← eq]
  exact a.ord.trans _ (a.parent _ s).act _ (a.parent _ g).act _ c.left (p.rise a s p.finish eq) m

theorem precedes (hp : p ∈ t.active) (e : t.lt p u) (g : Contact r t i j) : t.lt p i := by
  by_cases eq : i = u
  · subst i; exact e
  exact a.ord.trans _ hp _ c.left _ g.left e
    ((a.ord.trich _ g.left _ c.left eq).resolve_left (c.first _ _ g))

theorem end_disj : Apart r.d (z.labels r) (t.last u) (t.last v) :=
  (Region.apart (a.area_region (a.reach c.left))
    (a.disjoint (a.reach c.left) (a.reach c.right) c.other)).mono
      (a.last_area c.left) (a.last_area c.right)

theorem cross (hi : i ∈ t.last u) (hj : j ∈ t.last v) (e : r.d.Tight r.A i j) :
    i ∈ (t.output (t.own u)).suffix u ∧
      (i = u → j ∈ (t.output (t.own v)).suffix v) := by
  obtain ⟨p,q,h⟩ := a.exits_contact (a.reach c.left) (a.reach c.right) c.other
    ((a.end_out c.left).sub hi) ((a.end_out c.right).sub hj) e
  refine ⟨(a.suffix c.left p).mpr (c.first _ _ h),?_⟩
  intro eq
  subst i
  exact (a.suffix c.right q).mpr (c.second _ h)

theorem terminal : Certain r.d r.A (z.labels r) (t.last u ∪ t.last v) := by
  have ap := c.end_disj a
  have h : Seal r.d r.A (z.labels r) (t.last u ∪ t.last v) ∅ ∅ := by
    apply Seal.pair a.alt (a.last_firm c.left) (a.last_firm c.right) ap
      ⟨by simp,fun _ _ => Or.inr (by simp)⟩ c.edge
    · intro m hm i hi
      rw [union_empty] at hm
      have p := ports_subset hi
      have g := hm.empty.mem (mem_union_left (t.last v) p)
      have ne := hm.empty.ne (mem_union_left (t.last v) p)
      exact (c.cross a p (show m i ∈ t.last v by grind)
        (hm.empty.edge (mem_union_left _ p))).1
    · intro m hm hu
      rw [union_empty] at hm
      have p := ports_subset hu
      have n := hm.empty
      have g := n.mem (mem_union_left (t.last v) p)
      have ne := n.ne (mem_union_left (t.last v) p)
      have lp : Accept r.d r.A (z.labels r) (t.last u) ((t.output (t.own u)).suffix u) m := by
        refine ⟨hm.toLegal.part ap,?_⟩
        intro i hi
        have q := ports_subset hi
        have w := n.mem (mem_union_left (t.last v) q)
        have v0 := n.ne (mem_union_left (t.last v) q)
        exact (c.cross a q (show m i ∈ t.last v by grind) (n.edge (mem_union_left _ q))).1
      have eq := (a.last_firm c.left).force lp
      refine ⟨by grind,?_⟩
      intro i hi
      have q := ports_subset hi
      have w := n.mem (mem_union_right (t.last u) q)
      have v0 := n.ne (mem_union_right (t.last u) q)
      have l : m i ∈ t.last u := by grind
      have em : m i ∈ ports (t.last u) m :=
        mem_ports.mpr ⟨l,.inr (by rw [n.inv (mem_union_right _ q)]; exact ap.inr q)⟩
      exact (c.cross a l q (r.d.flip a.alt (n.edge (mem_union_right _ q)))).2
        (mem_singleton.mp (eq.subset em))
  simpa using h.certain (Certain.empty ..)

/-- Remove the earlier head, including the next inlet, with the entire
opposite arm still present. -/
theorem peel_left (ex : x ∈ ({u,v} : Finset V)) (ey : y ∈ ({u,v} : Finset V))
    (sk : k ∈ t.seen) (e : t.own (t.par k) = h) (n : h ∉ J) (p : Arm t x k J P)
    (q : Arm t y l L Q) (ds : Disjoint (insert h J) L)
    (first : ∀ j ∈ L, j ≠ l → t.lt (t.par k) (t.par j))
    (rest : Certain r.d r.A (z.labels r) (P ∪ Q)) :
    Certain r.d r.A (z.labels r) (t.stepSet h k ∪ P ∪ Q) := by
  have py := a.end_out (c.point ey)
  have s := a.separate ((Line.down sk e n p).nodes a) (q.nodes a) ds
  have r0 := a.par_node sk e
  have nh : h ∉ L := disjoint_left.mp ds (mem_insert_self ..)
  have lt := c.prior a ex p sk
  rw [union_assoc]
  refine Seal.certain (p.seal_more a (a.end_out (c.point ex)) sk e n (by simp)
    (s.right (q.sub a py)) ((q.room a py).trans a.room_live) ?_) rest
  intro i hi j hj edge
  obtain ⟨b,hb,g⟩ := mem_biUnion.mp (q.sub a py hj)
  by_cases v : b = l
  · subst b
    have ne : h ≠ l := fun he => nh (he.symm ▸ hb)
    have u := a.exits_contact r0 (q.root a) ne (a.bucket r0 hi) (q.head a py hj g) edge
    exact c.precedes a (a.parent _ sk).act lt u.2.2
  · exact a.earlier_fence (q.children _ hb v) (a.parent _ sk).act (first b hb v)
      _ (a.active r0 hi) _ g edge

omit c in
theorem other_parents (hp : p ∈ t.active) (sk : k ∈ t.seen)
    (path : Arm t y k L Q) (_n : l ∉ L) (e : t.lt p (t.par k)) :
    ∀ j ∈ insert l L, j ≠ l → t.lt p (t.par j) := by
  intro j hj ne
  have m := (mem_insert.mp hj).resolve_left ne
  by_cases eq : j = k
  · subst j; exact e
  exact a.ord.trans _ hp _ (a.parent _ sk).act _ (a.parent _ (path.full sk m)).act e
    (path.rise a sk m eq)

theorem two_aux (p : Arm t u h J P) (q : Arm t v l L Q)
    (ds : Disjoint J L) (n : ℕ) (bound : J.card + L.card ≤ n) :
    Certain r.d r.A (z.labels r) (P ∪ Q) := by
  have eu : u ∈ ({u,v} : Finset V) := by simp
  have ev : v ∈ ({u,v} : Finset V) := by simp
  induction n generalizing J L h l P Q with
  | zero =>
    have := card_pos.mpr (show J.Nonempty from ⟨h,p.start⟩)
    omega
  | succ n ih =>
    cases p with
    | last =>
      cases q with
      | last => exact c.terminal a
      | @down l b L Q sb eb nb tail =>
        rw [union_comm]
        apply c.peel_left a ev eu sb eb nb tail (Line.last (a.reach c.left)) ds.symm
          (by simp)
        rw [union_comm]
        rw [card_insert_of_notMem nb] at bound
        exact ih (Line.last (a.reach c.left)) tail (ds.mono_right (subset_insert ..)) (by omega)
    | @down h k J P sk ek nk tail =>
      rw [card_insert_of_notMem nk] at bound
      have recL := ih tail q (ds.mono_left (subset_insert ..)) (by omega)
      cases q with
      | last =>
        exact c.peel_left a eu ev sk ek nk tail (Line.last (a.reach c.right)) ds (by simp) recL
      | @down l b L Q sb eb nb tail' =>
        have pk := (a.parent _ sk).act
        have pb := (a.parent _ sb).act
        have ne : t.par k ≠ t.par b := by
          intro he
          have eq := ek.symm.trans ((congrArg t.own he).trans eb)
          exact disjoint_left.mp ds (mem_insert_self ..) (mem_insert.mpr (.inl eq))
        rcases a.ord.trich _ pk _ pb ne with g|g
        · exact c.peel_left a eu ev sk ek nk tail (Line.down sb eb nb tail') ds
            (other_parents a pk sb tail' nb g) recL
        rw [union_comm]
        apply c.peel_left a ev eu sb eb nb tail' (Line.down sk ek nk tail) ds.symm
          (other_parents a pb sk tail nk g)
        rw [union_comm]
        rw [card_insert_of_notMem nb] at bound
        exact ih (Line.down sk ek nk tail) tail' (ds.mono_right (subset_insert ..))
          (by rw [card_insert_of_notMem nk]; omega)

theorem two (p : Arm t u h J P) (q : Arm t v l L Q) (ds : Disjoint J L) :
    Certain r.d r.A (z.labels r) (P ∪ Q) :=
  c.two_aux a p q ds _ le_rfl

end Meet
end LDMI
