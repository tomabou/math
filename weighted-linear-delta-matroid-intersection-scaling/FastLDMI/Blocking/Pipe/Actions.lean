import FastLDMI.Blocking.Pipe.Plan

/-! Combination rules for a deferred comparison result. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {plan : Plan I K}

theorem Won.pick (h : Guide A S L) (t : Tip S L x y i)
    (s : Won A S L (A i) y R plan) (u : Arms.Dag.Top R i) :
    Won A S L x y (insert i R) (.add i plan) := by
  refine ⟨.add t.inL s.fits,?_⟩
  intro cl d k
  obtain ⟨P,g,b⟩ := s.actual cl d k
  exact ⟨_,.add g (t.height h.upper b.best.1 b.best.2.1).out,b.pick t h.upper u⟩

theorem Won.mask (h : Guide A S L) (a : Dye A S L U p)
    (r : Along (L \ U) p x) (v : ∀ i ∈ L \ U, y i = w i)
    (s : Won A S L x y R plan) :
    Won A S L x w (R ∪ U) plan := by
  refine ⟨s.fits,?_⟩
  intro cl d k
  obtain ⟨P,g,b⟩ := s.actual cl d k
  exact ⟨P,g,b.change h a r v⟩

theorem Won.put (h : Guide A S L) (a : Dye A S L U p)
    (r : Along (L \ U) p x) (l : Signal L x)
    (q : Along (L \ U) p z) (m : Signal L z)
    (v : ∀ i ∈ L \ U, y i = w i)
    (s : Won A S L x y R plan) :
    Won A S L z w (R ∪ U) (.put U L z plan) := by
  refine ⟨.put a Subset.rfl s.fits,?_⟩
  intro cl d k
  obtain ⟨P,g,b⟩ := s.actual cl d k.2
  obtain ⟨t,f,e,j⟩ := a.final h d k.1
  have u := sdiff_subset_sdiff (Subset.rfl (s:=L)) t
  obtain ⟨T,o⟩ := path h.upper e.sub z
  have q' : Path A S (whole cl U ∩ L) z T := by
    rw [inter_eq_left.mpr (e.sub.trans sdiff_subset)];exact o
  exact ⟨_,.put g q',(b.replace h e (j.chain (r.sub u)) l (j.chain (q.sub u)) m
    (fun i b => v i (u b)) o).down (union_subset_union Subset.rfl t)⟩

theorem Won.restore (h : Guide A S L) (a : Bond A S L U x z)
    (v : ∀ i ∈ L \ U, y i = w i)
    (s : Won A S L x y R plan) :
    ∃ V, U ⊆ V ∧ Won A S L z w (R ∪ U) (.put V L z plan) := by
  obtain ⟨V,t,p,d,r,q⟩ := a.proof
  exact ⟨V,t,(s.put h d r a.first q a.second
    (fun i b => v i (sdiff_subset_sdiff Subset.rfl t b))).down
      (union_subset_union Subset.rfl t)⟩

theorem Won.after (h : Guide A S L)
    (a : Bound A S L U (A i) y) (m : Signal L y)
    (u : i ∈ L \ S) (b : Won A S L (A i) x R plan) :
    Won A S L x y (R ∪ U) (.put U L y plan) := by
  obtain ⟨p,d,r,q⟩ := a
  exact (b.put h d r (h.field _ u) q m (fun _ _ => rfl)).swap

omit [Fintype I] in
theorem Bound.both (h : Guide A S L)
    (a : Bound A S L U (A i) y) (b : Bound A S L V (A i) x)
    (u : i ∈ L \ S) :
    Bound A S L (insert i (U ∪ V)) x y := by
  obtain ⟨p,d,k,s⟩ := a
  obtain ⟨r,e,f,t⟩ := b
  obtain ⟨z,g,l,w⟩ := d.join h e (h.field i u) k f
  have y₀ := h.base u
  have j := l.chain (k.sub (sdiff_subset_sdiff Subset.rfl subset_union_left))
  obtain ⟨c,v,_,n⟩ := y₀.join h g (h.field i u) (Along.refl ..) j
  rw [←singleton_union]
  refine ⟨c,v,n.chain ?_,n.chain ?_⟩
  · exact (w.chain (t.sub (sdiff_subset_sdiff Subset.rfl subset_union_right))).sub
      (sdiff_subset_sdiff Subset.rfl subset_union_right)
  exact (l.chain (s.sub (sdiff_subset_sdiff Subset.rfl subset_union_left))).sub
    (sdiff_subset_sdiff Subset.rfl subset_union_right)

end
end FastLDMI.Blocking.Route.Pipe
