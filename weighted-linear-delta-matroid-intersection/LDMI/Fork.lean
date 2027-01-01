import LDMI.Trail

/-! Remove the common prefix of two parent traces. Working with active
points instead of block names handles both contraction cases uniformly. -/

open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j g k h l u v : V} {t : Wood V}
  {J P Q S L R T U : Finset V}
set_option linter.unusedSectionVars false

def Wood.branch (t : Wood V) (u v : V) := t.orbit u \ t.orbit v

def Wood.Closed (t : Wood V) (Q : Finset V) :=
  ∀ i ∈ Q, t.own i ∈ t.seen → t.up i ∈ Q

structure Origin (t : Wood V) (P Q : Finset V) (h : V) : Prop where
  start : h ∈ t.roots ∧ Disjoint P Q ∨
    t.own h ∈ t.seen ∧ t.up h ∈ P ∩ Q ∧ ∀ i ∈ P ∩ Q, ¬t.lt (t.up h) i

namespace Trail
variable (p : Trail t h x P)
include p

theorem stay (s : t.Closed Q) (hx : x ∈ Q) : P ⊆ Q := by
  induction p with
  | one => exact singleton_subset_iff.mpr hx
  | add _ m _ ih => exact insert_subset hx (ih (s _ hx m))

variable (a : Forest I r z t)
include a

theorem root_closed (e : h ∈ t.roots) : t.Closed P :=
  fun _ hi => p.closed hi (by rw [a.root_own e]; exact a.root_free e)

theorem difference (hr : h ∈ t.roots) (s : t.Closed Q) (hx : x ∉ Q) :
    ∃ i, Trail t i x (P \ Q) ∧ Origin t P Q i := by
  induction p with
  | one e =>
    exact ⟨h,by rw [show ({h} : Finset V) \ Q = {h} by grind]; exact .one e,
      ⟨Or.inl ⟨hr,disjoint_singleton_left.mpr hx⟩⟩⟩
  | @add y S hy hs prev ih =>
    by_cases m : t.up y ∈ Q
    · have sub := prev.stay s m
      refine ⟨y,by rw [show insert y S \ Q = {y} by grind]; exact .one hy,
        ⟨Or.inr ⟨hs,mem_inter.mpr ⟨mem_insert_of_mem prev.finish,m⟩,?_⟩⟩⟩
      intro i hi
      have g : i ∈ S := by grind
      by_cases eq : i = t.up y
      · subst i; exact a.ord.irrefl _ prev.right
      exact a.ord.asymm (prev.act g) prev.right (prev.last a g eq)
    obtain ⟨i,u,v⟩ := ih m
    refine ⟨i,?_,?_⟩
    · rw [show insert y S \ Q = insert y (S \ Q) by grind]
      exact Trail.add hy hs u
    · rcases v.start with ⟨m,n⟩|⟨m,n,o⟩
      · exact ⟨Or.inl ⟨m,by grind⟩⟩
      · have eq : insert y S ∩ Q = S ∩ Q := by grind
        constructor; right; rw [eq]; exact ⟨m,n,o⟩

theorem excludes (hy : y ∈ t.active) (ne : t.own y ≠ t.own x) (e : r.d.Tight r.A y x) :
    y ∉ P := by
  intro m
  cases p with
  | one =>
    have g := mem_singleton.mp m
    exact ne (congrArg _ g)
  | @add x S hx hs prev =>
    have v := (mem_insert.mp m).resolve_left (fun g => ne (congrArg _ g))
    have u := a.inhospitable hs hy (a.at_exit hx) e
    have n : y ≠ t.up x := by
      intro h
      change t.lt (t.up x) y at u
      rw [← h] at u; exact a.ord.irrefl _ hy u
    exact a.ord.asymm prev.right hy u (prev.last a v n)

end Trail

structure Fork (t : Wood V) (u v h k : V) : Prop where
  left : Trail t h u (t.branch u v)
  right : Trail t k v (t.branch v u)
  start : h ∈ t.roots ∧ k ∈ t.roots ∨
    t.own h ∈ t.seen ∧ t.own k ∈ t.seen ∧ t.up h = t.up k ∧ t.up h ∈ t.orbit u ∩ t.orbit v

theorem Contact.fork (c : Contact r t u v) (a : Forest I r z t) : ∃ h k, Fork t u v h k := by
  obtain ⟨i,ri,p⟩ := a.trail c.left
  obtain ⟨j,rj,q⟩ := a.trail c.right
  obtain ⟨h,l,lh⟩ := p.difference a ri (q.root_closed a rj) (q.excludes a c.left c.other c.edge)
  obtain ⟨k,m,mk⟩ := q.difference a rj (p.root_closed a ri)
    (p.excludes a c.right c.other.symm (r.d.flip a.alt c.edge))
  refine ⟨h,k,l,m,?_⟩
  rcases lh.start with ⟨hr,d⟩|⟨hs,hb,he⟩ <;> rcases mk.start with ⟨kr,g⟩|⟨ks,kb,ke⟩
  · exact Or.inl ⟨hr,kr⟩
  · exact False.elim (disjoint_left.mp d (mem_inter.mp kb).2 (mem_inter.mp kb).1)
  · exact False.elim (disjoint_left.mp g (mem_inter.mp hb).2 (mem_inter.mp hb).1)
  right
  have h1 := a.up_active l.left hs
  have h2 := a.up_active m.left ks
  refine ⟨hs,ks,?_,hb⟩
  by_contra n
  rw [inter_comm] at kb ke
  exact (a.ord.trich _ h1 _ h2 n).elim (he _ kb) (ke _ hb)

namespace Fork
variable (f : Fork t u v h k)
include f

theorem swap : Fork t v u k h := by
  refine ⟨f.right,f.left,?_⟩
  rcases f.start with s|⟨m,n,p,e⟩
  · exact .inl s.symm
  · exact .inr ⟨n,m,p.symm,by rw [← p,inter_comm]; exact e⟩

theorem disjoint : Disjoint (t.branch u v) (t.branch v u) := by unfold Wood.branch; grind
theorem diff : h ≠ k :=
  fun e => disjoint_left.mp f.disjoint f.left.start (e.symm ▸ f.right.start)

variable (a : Forest I r z t)
include a

theorem off : t.up h ∉ t.branch u v ∧ t.up h ∉ t.branch v u ∨ h ∈ t.roots := by
  rcases f.start with c|⟨_,_,_,e⟩
  · exact Or.inr c.1
  · left; unfold Wood.branch; grind

theorem overlap (hi : i ∈ t.branch u v) (hj : j ∈ t.branch v u)
    (e : t.own i = t.own j) : i = h ∧ j = k := by
  have g : t.up i = t.up j := congrArg t.par e
  by_cases n : i = h
  · subst i
    refine ⟨rfl,?_⟩
    by_contra m
    obtain ⟨s,p⟩ := f.right.pred hj m
    rcases f.off a with b|b
    · exact b.2 (g.symm ▸ p)
    rw [a.root_own b] at e
    exact a.root_free b (e.symm ▸ s)
  obtain ⟨s,p⟩ := f.left.pred hi n
  by_cases m : j = k
  · subst j
    rcases f.swap.off a with b|b
    · exact False.elim (b.2 (g ▸ p))
    rw [a.root_own b] at e
    exact False.elim (a.root_free b (e ▸ s))
  exact False.elim (disjoint_left.mp f.disjoint p (g.symm ▸ (f.right.pred hj m).2))

theorem share (hi : i ∈ t.arc (t.branch u v)) (hj : i ∈ t.arc (t.branch v u)) :
    i = t.own h ∧ i = t.own k := by
  obtain ⟨x,hx,e⟩ := mem_image.mp hi
  obtain ⟨y,hy,b⟩ := mem_image.mp hj
  obtain ⟨m,n⟩ := f.overlap a hx hy (e.trans b.symm)
  subst x y
  exact ⟨e.symm,b.symm⟩

theorem disj (n : t.own h ≠ t.own k) :
    Disjoint (t.arc (t.branch u v)) (t.arc (t.branch v u)) :=
  disjoint_left.mpr fun _ hi hj => n ((f.share a hi hj).1.symm.trans (f.share a hi hj).2)

theorem distinct (r1 : h ∈ t.roots) (r2 : k ∈ t.roots) : t.own h ≠ t.own k := by
  rw [a.root_own r1,a.root_own r2]; exact f.diff

theorem shared_fwd (e : t.own h = t.own k) : t.own h ∈ t.fwd := by
  have m := a.key f.left.left
  have n := a.key f.right.left
  rw [← e] at n
  by_contra g
  rw [Wood.bucket_single g,mem_singleton] at m n
  exact f.diff (m.trans n.symm)

end Fork
end LDMI
