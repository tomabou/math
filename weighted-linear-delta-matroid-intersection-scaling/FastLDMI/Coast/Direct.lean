import FastLDMI.Coast.Branch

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


/-- A nonzero coordinate row on this component serves as its defining
linear form, up to rescaling. -/
def Row (B : Matrix V V K) (s : Finset V) (X : Site V K) :=
  ∃ j ∈ s, j ∉ X.zone ∧ B X.pivot j ≠ 0 ∧
    ∀ i ∈ X.zone, B i j = X.normal i * B X.pivot j

omit [Fintype V] [DecidableEq V] in
theorem Row.sub (x : Row B s X) (n : s ⊆ t) : Row B t X := by
  obtain ⟨i,m,d,e,g⟩ := x
  exact ⟨i,n m,d,e,g⟩

omit [Fintype V] [DecidableEq V] in
theorem row (c : Cross B X.zone t X.normal (B X.pivot))
    (n : ∃ j ∈ t, B X.pivot j ≠ 0) (m : t ⊆ s) : Row B s X := by
  obtain ⟨i,k,v⟩ := n
  exact ⟨_,m k,disjoint_left.mp c.disjoint.symm k,v,fun _ y => c.entries _ y _ k⟩

theorem view {U : Finset I} {F : I → Site V K}
    (d : Survey q B s f F U) (m : Mirror h q s) (b : ∀ i, h (h i) = h i) :
    View h B s f F U :=
  ⟨m.calm b d.clean,d.sub,fun _ u => (m.bright (d.sub _ u)).mpr (d.active _ u),
    d.disjoint,d.orth,d.source,d.off,d.vanish,fun _ => m.test.trans (d.exact _)⟩

theorem map {U : Finset I} {F : I → Site V K}
    (d : Survey q B s f F U) (z : Poured q B s F U P t)
    (m : Mirror h q s) (b : ∀ i, h (h i) = h i) :
    MapOK h B s f P t :=
  ⟨_,_,_,view d m b,(of_march z.march m).journey,z.cover,z.rest⟩

theorem locate (w : Trek h B s f P t) (e : X ∈ P) (m : Gale.Paired h X.zone) :
    f X.pivot ≠ 0 ∨ Row B s X := by
  obtain ⟨L,R,rfl⟩ := List.append_of_mem e
  obtain ⟨u,l,o⟩ := w.split
  obtain ⟨v,_,_,rfl,d,y⟩ := o.step
  by_cases g : f X.pivot = 0
  · exact Or.inr (row d (o.contact d y m g) (subset_union_right.trans l.sub))
  exact .inl g

theorem top (e : Trek h B s f P t) (m : Gale.Paired h X.zone) (k : X ∈ P)
    (d : Cross B s u f g) (b : ∃ j ∈ u, g j ≠ 0) : Row B (s ∪ u) X := by
  rcases locate e k m with y|y
  · obtain ⟨j,n,z⟩ := b
    obtain ⟨a,r,_⟩ := e.march.member k
    have p := r a.mem
    refine ⟨j,mem_union_right _ n,disjoint_left.mp (d.disjoint.mono_left r).symm n,
      by rw [d.entries _ p _ n];exact mul_ne_zero y z,?_⟩
    intro i l
    rw [d.entries _ (r l) _ n,d.entries _ p _ n,e.fixed X k _ l];ring
  exact y.sub subset_union_left

theorem fromSlice (e : Slice q B s P) (m : Mirror h q s)
    (b : ∀ i, h (h i) = h i) (k : X ∈ P) : X.zone.card ≤ 2 ∨ Row B s X := by
  induction e with
  | nil => simp at k
  | one _ _ n => rw [List.mem_singleton.mp k];exact Or.inl n
  | join _ _ c g w o _ _ l r =>
    have a := m.sub subset_union_left
    rcases List.mem_append.mp k with k|k
    · rcases List.mem_append.mp k with k|k
      · exact Or.inr (top (map w o a b).trek
          (a.paired.sub (o.march.member k).2.1) k c g)
      exact (l (a.sub o.march.sub) k).imp_right (fun z => z.sub
        (o.march.sub.trans subset_union_left))
    exact (r (m.sub subset_union_right) k).imp_right (fun z => z.sub subset_union_right)


end
end FastLDMI.Coast
