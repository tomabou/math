import GMP.Cluster.Rake.Band

/-!
# Maintaining all current boundaries locally

Each incident edge at the lower boundary of a slot belongs to that
slot or one of its children. This property is preserved when removing
one child, and decides whether their shared vertex is retained.
-/

namespace GMP.Cluster.Rake

abbrev Labels := ℕ → Band

def included (a : Slots) (L : Labels) (x e : ℕ) :=
  e ∈ (L x).region ∨ ∃ y, Child a x y ∧ e ∈ (L y).region

structure Frame (N : ℕ) (f : Shape) (a : Slots) (L : Labels) : Prop where
  exact : ∀ x, Live a x → Band.Exact N f (L x)
  top : ∀ x, Live a x → ((L x).top = 0 ↔ x = 1)
  low : ∀ x, Live a x → ((L x).low = 0 ↔ (a x).left = 0)
  link : ∀ x y, Child a x y → (L x).low = (L y).top
  apart : ∀ x, Live a x → ∀ y, Live a y → x ≠ y → Disjoint (L x).region (L y).region
  cover : ∀ x, Live a x → (L x).low ≠ 0 → ∀ e, Valid N e → contact f e (L x).low →
    included a L x e

variable {N i x y : ℕ} {a : Slots} {L M : Labels} {f : Shape}

def rake (a : Slots) (x : ℕ) := decide ((a x).right ≠ 0)

theorem Frame.live_low (p : Frame N f a L) (h : Arbor N a) (edge : Child a x y) :
    (L x).low ≠ 0 :=
  fun eq => h.no_child ((p.low _ edge.1).mp eq) edge

theorem Frame.middle (p : Frame N f a L) (h : Arbor N a) (q : Legal a x y) :
    frontier N f ((L x).region ∪ (L y).region) (L x).low ↔ rake a x = true := by
  have e := q.child
  have live := e.1
  obtain ⟨xy,ly⟩ := h.below x y e
  have middle := p.live_low h e
  rw [rake,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨f',hf,touch,out⟩⟩ unary
    apply out
    rcases p.cover x live middle f' hf touch with mem|⟨z,edge,mem⟩
    · exact .inl mem
    have pos := e.2.1
    have first := e.2.2
    have pos' := edge.2.1
    have second := edge.2.2
    have same : z = y := by omega
    exact .inr (same ▸ mem)
  intro binary
  obtain ⟨s,distinct,_⟩ := h.sibling e binary
  obtain ⟨lt,ls⟩ := h.below _ _ s
  obtain ⟨d,hd,u,yes⟩ := ((p.exact _ live).equal _ middle |>.mp (.inr rfl)).2.1
  obtain ⟨k,hk,v,seen⟩ := ((p.exact _ ls).equal _ middle |>.mp (.inl (p.link _ _ s))).2.1
  refine ⟨⟨d,hd,u,.inl yes⟩,⟨k,hk,v,?_⟩⟩
  rintro (a|b)
  · exact Set.disjoint_left.mp (p.apart _ live _ ls lt.ne) a seen
  exact Set.disjoint_left.mp (p.apart _ ls _ ly distinct) seen b

theorem Frame.combine (p : Frame N f a L) (h : Arbor N a) (q : Legal a x y) :
    Band.Exact N f ((L x).join (L y) (rake a x)) := by
  have live := q.child.1
  obtain ⟨lt,ly⟩ := h.below _ _ q.child
  exact (p.exact _ live).merge (p.exact _ ly) (p.link _ _ q.child) (p.live_low h q.child)
    (p.apart _ live _ ly lt.ne)
    (fun h => (p.low _ ly).mpr (q.leaf (of_decide_eq_true h))) (p.middle h q)

structure Moved (a : Slots) (L M : Labels) (x y : ℕ) : Prop where
  main : M x = (L x).join (L y) (rake a x)
  rest : ∀ z, Live a z → z ≠ x → z ≠ y → M z = L z

theorem Moved.more (m : Moved a L M x y) (z : ℕ) (live : Live a z)
    (ny : z ≠ y) : (L z).region ⊆ (M z).region := by
  by_cases eq : z = x
  · subst z
    rw [m.main]
    exact Set.subset_union_left
  rw [m.rest _ live eq ny]

theorem Moved.top (m : Moved a L M x y) (z : ℕ) (live : Live a z)
    (ny : z ≠ y) : (M z).top = (L z).top := by
  by_cases eq : z = x
  · subst z; rw [m.main]; rfl
  rw [m.rest _ live eq ny]

theorem Frame.separate (p : Frame N f a L) (h : Arbor N a) (q : Legal a x y)
    (m : Moved a L M x y) {z : ℕ} (lz : Live a z) (nx : z ≠ x) (ny : z ≠ y) :
    Disjoint (M x).region (M z).region := by
  rw [m.main,m.rest z lz nx ny]
  exact Set.disjoint_union_left.mpr ⟨p.apart x q.child.1 _ lz (Ne.symm nx),
    p.apart y (h.below _ _ q.child).2 _ lz (Ne.symm ny)⟩

theorem Frame.moved_link (p : Frame N f a L) (h : Arbor N a) (q : Legal a x y)
    (pos : 0 < i) (m : Moved a L M x y) {z u : ℕ} (ch : Child (change a x y i) z u) :
    (M z).low = (M u).top := by
  obtain ⟨_,lu⟩ := (h.merged q pos).below _ _ ch
  obtain ⟨old,ny⟩ := (h.live_change q pos _).mp lu
  rw [m.top u old ny]
  rcases (h.arc q pos z u).mp ch with ⟨zy,⟨edge,ne⟩|⟨rfl,edge⟩⟩
  · by_cases same : z = x
    · subst z
      have binary : (a x).right ≠ 0 := by
        intro zero
        have e := edge.2.2
        have f := q.child.2.2
        have a := edge.2.1
        have b := q.child.2.1
        omega
      rw [m.main]
      simpa [Band.join,rake,binary] using p.link _ _ edge
    rw [m.rest _ edge.1 same zy]
    exact p.link _ _ edge
  have unary : (a z).right = 0 := by
    by_contra binary
    exact h.no_child (q.leaf binary) edge
  rw [m.main]
  simpa [Band.join,rake,unary] using p.link _ _ edge

end GMP.Cluster.Rake
