import FastLDMI.Coast.Route

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}


theorem first (w : Trek h B s f (P ++ N) t) (m : Gale.Paired h s)
    (b : ∀ X ∈ P, f X.pivot = 0) : Open h B s P := by
  rintro L X R rfl
  have e := b X (by simp)
  rw [List.append_assoc,List.cons_append] at w
  obtain ⟨_,l,v⟩ := w.split
  obtain ⟨u,_,_,rfl,d,n⟩ := v.step
  exact ⟨_,l,d,v.contact d n (m.sub (subset_union_left.trans l.sub)) e⟩

theorem move (w : Journey h B s P t) (c : Cross B s u f g)
    (o : ∀ X ∈ P, X.off f) : Journey h B (s ∪ u) P (t ∪ u) := by
  apply w.lift c.disjoint
  intro X y i n j a
  obtain ⟨b,z,_⟩ := w.member y
  rw [c.entries _ (z n) _ a,c.entries _ (z b.mem) _ a,o _ y _ n];ring

theorem next (w : Trek h B s f P t) (m : Gale.Paired h s)
    (c : Cross B s u f g) (e : ∃ j ∈ u, g j ≠ 0) : Open h B (s ∪ u) P := by
  rintro L X R rfl
  obtain ⟨_,l,v⟩ := w.split
  obtain ⟨d,x,o,rfl,b,n⟩ := v.step
  have r : Cross B X.zone u X.normal (B X.pivot) := by
    refine ⟨c.disjoint.mono_left (subset_union_left.trans l.sub),?_⟩
    intro i k j a
    rw [c.entries _ (l.sub (mem_union_left _ k)) _ a,
      c.entries _ (l.sub (mem_union_left _ x.mem)) _ a,o i k]
    ring
  have y := move l c (fun _ n => w.fixed _ (List.mem_append_left _ n))
  rw [union_assoc] at y
  refine ⟨_,y,b.join_right r,?_⟩
  by_cases h : f X.pivot = 0
  · obtain ⟨i,k,g⟩ := v.contact b n (m.sub (subset_union_left.trans l.sub)) h
    exact ⟨i,mem_union_left _ k,g⟩
  obtain ⟨j,k,g⟩ := e
  refine ⟨j,mem_union_right _ k,?_⟩
  rw [c.entries _ (l.sub (mem_union_left _ x.mem)) _ k]
  exact mul_ne_zero h g


end
end FastLDMI.Coast
