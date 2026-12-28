import GMP.Time.Search.OrbitLine

/-!
# Splitting a finite subset at its final separation
-/

namespace GMP.Search.Orbit

open Mini

structure Cut (p : Line) (s a b : SetOf) (t : ℕ) : Prop where
  time : t ≤ p.last
  divides : a ∪ b = s
  separate : ∀ {i j}, i ∈ a → j ∈ b → ¬ p.atTime t i j
  left : a.Nonempty
  right : b.Nonempty
  before : t < p.last → p.full t a ∧ p.full t b
  after : t < p.last → p.full (t+1) s

variable {p : Line} {s a b : SetOf} {t : ℕ}

theorem Cut.swap (d : Cut p s a b t) : Cut p s b a t :=
  ⟨d.time,(Finset.union_comm ..).trans d.divides,
    fun v w h => d.separate w v ((p.equiv t d.time).symm h),
    d.right,d.left,fun h => (d.before h).symm,d.after⟩

theorem Cut.disjoint (d : Cut p s a b t) : Disjoint a b :=
  Finset.disjoint_left.mpr fun i u v => d.separate u v ((p.equiv _ d.time).refl i)

theorem Cut.sum (d : Cut p s a b t) : s.card = a.card+b.card :=
  d.divides ▸ Finset.card_union_of_disjoint d.disjoint

theorem Cut.mem_left (d : Cut p s a b t) {i : ℕ} (h : i ∈ a) : i ∈ s :=
  d.divides ▸ Finset.mem_union_left _ h

theorem Cut.notFull (d : Cut p s a b t) : ¬ p.full t s := by
  obtain ⟨i,h⟩ := d.left
  obtain ⟨j,g⟩ := d.right
  exact fun f => d.separate h g (f _ (d.mem_left h) _ (d.swap.mem_left g))

theorem Line.cut (p : Line) (h : 1 < s.card) :
    ∃ a b t, Cut p s a b t := by
  classical
  obtain ⟨t,u,f,n⟩ := p.first_link h
  unfold full at n
  push Not at n
  obtain ⟨i,y,j,z,m⟩ := n
  let a := s.filter (p.atTime t i)
  let b := s.filter (fun v => ¬p.atTime t i v)
  have e := p.equiv t u
  refine ⟨a,b,t,u,?_,?_,⟨i,Finset.mem_filter.mpr ⟨y,e.refl _⟩⟩,
    ⟨j,Finset.mem_filter.mpr ⟨z,m⟩⟩,?_,f⟩
  · exact Finset.filter_union_filter_not_eq _ _
  · intro x v l r g
    exact (Finset.mem_filter.mp r).2 (e.trans (Finset.mem_filter.mp l).2 g)
  intro g
  have w : ∀ x ∈ b, p.atTime t j x := by
    intro x q
    obtain ⟨inS,off⟩ := Finset.mem_filter.mp q
    exact (p.binary g (f g) y z m x inS).resolve_left off
  exact ⟨fun _ x _ v => e.trans (e.symm (Finset.mem_filter.mp x).2)
      (Finset.mem_filter.mp v).2,
    fun _ x _ v => e.trans (e.symm (w _ x)) (w _ v)⟩

end GMP.Search.Orbit

