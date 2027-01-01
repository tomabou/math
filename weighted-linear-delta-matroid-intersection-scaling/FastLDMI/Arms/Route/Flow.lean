import FastLDMI.Arms.TF.Printed

/-! # Exact route along a one-source survey

If both sides are selected then the test at the earlier side uses
only the free source. The fixed source is proportional to the
boundary row and moves to the test on the later side.
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Route
open Polar TF

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {X Y : Site V K} {P Q L : List (Site V K)} {f r g x y : V → K}


structure Flow (h : V → V) (B : Matrix V V K) (f : V → K)
    (s : Finset V) (P : List (Site V K)) (t : Finset V) : Prop where
  clean : Clean h B s
  march : March h B s P t
  fixed : ∀ X ∈ P, X.off f
  dark : ∀ i ∈ t, f i = 0

namespace Flow

theorem step (d : Flow h B f s (X :: P) t) :
    ∃ u, X.Active h B ∧ X.off f ∧ Clean h B X.zone ∧ s = X.zone ∪ u ∧
      Cross B X.zone u X.normal (B X.pivot) ∧ Flow h B f u P t := by
  obtain ⟨u,a,e,c,m⟩ := d.march.step
  have b := d.clean
  rw [e] at b
  exact ⟨u,a,d.fixed _ (.head _),b.restrict subset_union_left a.whole,e,c,
    c.clean a b,m,fun _ n => d.fixed _ (.tail _ n),d.dark⟩

theorem last (d : Flow h B f s [] t) : ¬hit h B s f r := by
  rw [d.march.last]; exact fun z => z.nonzero d.dark

end Flow

def Ends (h : V → V) (B : Matrix V V K) (f : V → K)
    (X : Site V K) (u : Finset V) (q : Finset V) :=
  (q = ∅ ∧ f X.pivot ≠ 0) ∨ (Packet h u q ∧ KernelTest B q f (B X.pivot))

omit [DecidableEq V] in
theorem local_scale (d : X.off f) (n : Supp X.zone x) :
    f ⬝ᵥ x = f X.pivot * (X.normal ⬝ᵥ x) := by
  rw [dotProduct_comm,support_dot n (w := f X.pivot • X.normal) d,dotProduct_comm,
    smul_dotProduct,smul_eq_mul]

theorem single (d : X.off f) (k : Clean h B X.zone)
    (m : Packet h X.zone q) :
    KernelTest B q f r ↔ r ⬝ᵥ echo B q X.normal ≠ 0 ∧ f X.pivot ≠ 0 := by
  have c := m.broken k
  obtain ⟨x,y,l⟩ := c.twin
  rw [← c.signal X.normal r,l.rep f,l.rep X.normal,wedge_dot,wedge_dot,
    local_scale d (l.left.mono m.sub),local_scale d (l.right.mono m.sub),
    mul_assoc,mul_assoc,← mul_sub,mul_ne_zero_iff,and_comm]

theorem across (d : X.off f) (k : Clean h B X.zone)
    (c : Cross B X.zone u X.normal (B X.pivot)) (z : Clean h B u)
    (m : Packet h X.zone q) (n : Packet h u t) :
    KernelTest B (q ∪ t) f r ↔ r ⬝ᵥ echo B q X.normal ≠ 0 ∧
      KernelTest B t f (B X.pivot) := by
  have b := m.broken k
  have y := n.broken z
  have x := d.silent (Site.Active.inside m.sub (b.flat X.normal))
  rw [(c.restrict m.sub n.sub).factor b y,wedge_dot,x,zero_mul,zero_sub,neg_ne_zero,
    mul_ne_zero_iff,test_swap,y.signal,and_comm]

theorem passage (d : X.off f) (k : Clean h B X.zone)
    (c : Cross B X.zone u X.normal (B X.pivot)) (z : Clean h B u)
    (m : Packet h X.zone q) (n : t ⊆ u) (w : Whole h t) :
    KernelTest B (q ∪ t) f r ↔ r ⬝ᵥ echo B q X.normal ≠ 0 ∧ Ends h B f X u t := by
  by_cases y : t.Nonempty
  · have a : Packet h u t := ⟨n,w,y⟩
    simp only [across d k c z m a,Ends,y.ne_empty,false_and,false_or,a,true_and]
  rw [not_nonempty_iff_eq_empty.mp y]
  have e : ¬Packet h u ∅ := fun p => not_nonempty_empty p.nonempty
  simp only [union_empty,single d k m,Ends,e,false_and,or_false,true_and]

end FastLDMI.Arms.Route

/-! # The exact reachability recurrence -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Route
open Polar TF

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {X Y : Site V K} {P Q L : List (Site V K)} {f r g x y : V → K}


def Viable (h : V → V) (B : Matrix V V K) (f : V → K) (X : Site V K)
    (u : Finset V) := f X.pivot ≠ 0 ∨ hit h B u f (B X.pivot)

def Works (h : V → V) (B : Matrix V V K) (s : Finset V)
    (f r : V → K) (q : Finset V) := Packet h s q ∧ KernelTest B q f r

omit [DecidableEq V] in
theorem viable_iff : Viable h B f X u ↔ ∃ t, Ends h B f X u t := by
  constructor
  · rintro (b|⟨t,m,n,y⟩)
    · exact ⟨∅,.inl ⟨rfl,b⟩⟩
    exact ⟨t,.inr ⟨⟨m,n,nonempty_of_test y⟩,y⟩⟩
  rintro ⟨t,(z|q)⟩
  · exact Or.inl z.2
  exact Or.inr ⟨t,q.1.sub,q.1.whole,q.2⟩

omit [DecidableEq V] in
theorem Ends.valid (b : Ends h B f X u t) : t ⊆ u ∧ Whole h t :=
  b.elim (fun e => e.1.symm ▸ ⟨empty_subset _,Whole.empty _⟩) (fun o => ⟨o.1.sub,o.1.whole⟩)

omit [DecidableEq V] in
theorem Works.hit (v : Works h B s f r q) : Arms.hit h B s f r :=
  ⟨q,v.1.sub,v.1.whole,v.2⟩

theorem path (d : X.off f) (k : Clean h B X.zone)
    (c : Cross B X.zone u X.normal (B X.pivot)) (z : Clean h B u)
    (m : Works h B X.zone X.normal r q) (n : Ends h B f X u t) :
    Works h B (X.zone ∪ u) f r (q ∪ t) :=
  ⟨⟨union_subset_union m.1.sub n.valid.1,m.1.whole.join n.valid.2,
    m.1.nonempty.mono subset_union_left⟩,(passage d k c z m.1 n.valid.1 n.valid.2).mpr
      ⟨((m.1.broken k).signal _ _).mp m.2,n⟩⟩

theorem cut (d : X.off f) (k : Clean h B X.zone)
    (c : Cross B X.zone u X.normal (B X.pivot)) (z : Clean h B u)
    (w : Works h B (X.zone ∪ u) f r q) (b : (q ∩ X.zone).Nonempty) :
    Works h B X.zone X.normal r (q ∩ X.zone) ∧ Ends h B f X u (q \ X.zone) := by
  have n : Packet h X.zone (q ∩ X.zone) := ⟨inter_subset_right,w.1.whole.meet k.whole,b⟩
  have m : q \ X.zone ⊆ u := by
    intro i y
    obtain ⟨l,j⟩ := mem_sdiff.mp y
    exact (mem_union.mp (w.1.sub l)).resolve_left j
  have y : q ∩ X.zone ∪ q \ X.zone = q := by rw [union_comm,sdiff_union_inter]
  obtain ⟨v,u⟩ := (passage d k c z n m (w.1.whole.diff k.whole)).mp (by rw [y];exact w.2)
  exact ⟨⟨n,((n.broken k).signal _ _).mpr v⟩,u⟩

theorem exhaust (a : X.Active h B) (d : X.off f) (k : Clean h B X.zone)
    (c : Cross B X.zone u X.normal (B X.pivot)) (z : Clean h B u)
    (w : Works h B (X.zone ∪ u) f r q)
    (m : ¬(Viable h B f X u ∧ ¬X.off r)) : Works h B u f r q := by
  have e : ¬(q ∩ X.zone).Nonempty := by
    intro p
    obtain ⟨j,l⟩ := cut d k c z w p
    exact m ⟨viable_iff.mpr ⟨_,l⟩,(a.iff k Subset.rfl r).mp j.hit⟩
  refine ⟨⟨?_,w.1.whole,w.1.nonempty⟩,w.2⟩
  exact fun i y => (mem_union.mp (w.1.sub y)).resolve_left (fun l => e ⟨i,mem_inter.mpr ⟨y,l⟩⟩)

theorem reachable (a : X.Active h B) (d : X.off f) (k : Clean h B X.zone)
    (c : Cross B X.zone u X.normal (B X.pivot)) (z : Clean h B u) :
    hit h B (X.zone ∪ u) f r ↔ (Viable h B f X u ∧ ¬X.off r) ∨ hit h B u f r := by
  constructor
  · rintro ⟨q,m,n,v⟩
    by_cases y : Viable h B f X u ∧ ¬X.off r
    · exact Or.inl y
    exact Or.inr (exhaust a d k c z ⟨⟨m,n,nonempty_of_test v⟩,v⟩ y).hit
  rintro (⟨n,b⟩|m)
  · obtain ⟨q,w,l,v⟩ := a.power r b
    obtain ⟨t,e⟩ := viable_iff.mp n
    exact (path d k c z ⟨⟨w,l,nonempty_of_test v⟩,v⟩ e).hit
  exact m.mono subset_union_right

end FastLDMI.Arms.Route

/-! # Inclusion maximality follows by choosing the first viable component -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Route
open Polar TF

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {X Y : Site V K} {P Q L : List (Site V K)} {f r g x y : V → K}

def Answer (h : V → V) (B : Matrix V V K) (s : Finset V)
    (f r : V → K) (a : Finset V) :=
  (a = ∅ ∧ ¬hit h B s f r) ∨
  (Works h B s f r a ∧ ∀ q, a ⊆ q → Works h B s f r q → a = q)

namespace Answer

omit [DecidableEq V] in
theorem within (p : Answer h B s f r q) : q ⊆ s :=
  p.elim (fun m => m.1.symm ▸ empty_subset _) (fun m => m.1.1.sub)

theorem skip (a : X.Active h B) (d : X.off f) (k : Clean h B X.zone)
    (c : Cross B X.zone u X.normal (B X.pivot)) (z : Clean h B u)
    (m : ¬(Viable h B f X u ∧ ¬X.off r)) (b : Answer h B u f r q) :
    Answer h B (X.zone ∪ u) f r q := by
  rcases b with ⟨e,t⟩|⟨w,v⟩
  · exact .inl ⟨e,fun y => ((reachable a d k c z).mp y).elim m t⟩
  exact .inr ⟨⟨⟨w.1.sub.trans subset_union_right,w.1.whole,w.1.nonempty⟩,w.2⟩,
    fun _ l y => v _ l (exhaust a d k c z y m)⟩

omit [DecidableEq V] in
theorem ends (v : Viable h B f X u) (p : Answer h B u f (B X.pivot) q) :
    Ends h B f X u q ∧ ∀ t, q ⊆ t → Ends h B f X u t → q = t := by
  rcases p with ⟨e,n⟩|⟨w,y⟩
  · refine ⟨.inl ⟨e,v.resolve_right n⟩,fun t _ b => ?_⟩
    exact b.elim (fun h => e.trans h.1.symm) (fun k => (n (Works.hit k)).elim)
  refine ⟨.inr w,fun t m b => ?_⟩
  exact b.elim (fun h => ((w.1.nonempty.mono m).ne_empty h.1).elim) (y _ m)

theorem take (d : X.off f) (k : Clean h B X.zone)
    (c : Cross B X.zone u X.normal (B X.pivot)) (z : Clean h B u)
    (v : Viable h B f X u) (p : Maximal h B X r q)
    (y : Answer h B u f (B X.pivot) t) :
    Answer h B (X.zone ∪ u) f r (q ∪ t) := by
  obtain ⟨v,m⟩ := ends v y
  refine .inr ⟨path d k c z p.1 v,fun a n b => ?_⟩
  have g : q ⊆ a ∩ X.zone := subset_inter (subset_union_left.trans n) p.1.1.sub
  have e : t ⊆ a \ X.zone := fun i h => mem_sdiff.mpr
    ⟨n (mem_union_right _ h),disjoint_left.mp c.disjoint.symm (v.valid.1 h)⟩
  obtain ⟨o,l⟩ := cut d k c z b (p.1.1.nonempty.mono g)
  rw [p.2 _ g o,m _ e l,union_comm,sdiff_union_inter]

end Answer
end FastLDMI.Arms.Route
