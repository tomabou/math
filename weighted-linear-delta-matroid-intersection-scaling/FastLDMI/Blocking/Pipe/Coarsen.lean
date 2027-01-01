import FastLDMI.Blocking.Pipe.Forced

/-! Every certified nonempty color can be enlarged to a later
merged color before restoring a path. The input column only changes
by a scalar on the remaining exterior rows. -/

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

omit [Fintype I]

theorem Dye.grow (h : Guide A S L) (a : Dye A S L U p)
    (b : Dye A S L V r) (u : U ⊆ V) (m : U.Nonempty) :
    Along (L \ V) r p := by
  obtain ⟨i,k,g⟩ := h.earlier a.sub m
  exact (b.one i (u k)).chain
    (((a.one i k).rev g).sub (sdiff_subset_sdiff Subset.rfl u))

theorem Dye.enlarge (h : Guide A S L) (a : Dye A S L U p)
    (b : Dye A S L V r) (u : U ⊆ V) (m : U.Nonempty)
    (o : Along (L \ U) p x) : Along (L \ V) r x :=
  (a.grow h b u m).chain (o.sub (sdiff_subset_sdiff Subset.rfl u))

theorem Dye.overlap (h : Guide A S L) (a : Dye A S L U p)
    (b : Dye A S L V r) (v : i ∈ U) (w : i ∈ V) :
    ∃ x, Dye A S L (U ∪ V) x := by
  obtain ⟨x,k,_⟩ := a.join h b (h.field _ (a.sub v)) (a.one _ v) (b.one _ w)
  exact ⟨x,k⟩

/-- A partition of the live transit positions into rank-one classes.
`cl` is the bit mask of the class, shared by all its members. -/
structure Partition (A : I → I → K) (S L : Finset I) (cl : I → Finset I) : Prop where
  own : ∀ i ∈ L \ S, i ∈ cl i
  rank : ∀ i ∈ L \ S, ∃ p, Dye A S L (cl i) p
  same : ∀ i ∈ L \ S, ∀ j ∈ cl i, cl j = cl i

variable {cl : I → Finset I}

def Grouped (cl : I → Finset I) (U : Finset I) :=
  ∀ i ∈ U, ∀ j ∈ U, cl i = cl j

def whole (cl : I → Finset I) (U : Finset I) := U.biUnion cl

theorem Grouped.classOf (g : Grouped cl U) (v : i ∈ U) :
    whole cl U = cl i := by
  ext j
  rw [whole,mem_biUnion]
  exact ⟨fun ⟨k,t,r⟩ => (g k t i v) ▸ r,fun m => ⟨i,v,m⟩⟩

theorem Dye.final (h : Guide A S L) (a : Dye A S L U p)
    (t : Partition A S L cl) (g : Grouped cl U) :
    U ⊆ whole cl U ∧ ∃ r, Dye A S L (whole cl U) r ∧
      Along (L \ whole cl U) r p := by
  by_cases m : U.Nonempty
  · obtain ⟨i,v⟩ := m
    rw [g.classOf v]
    have s : U ⊆ cl i := fun j e => (g j e i v) ▸ t.own j (a.sub e)
    obtain ⟨r,d⟩ := t.rank i (a.sub v)
    exact ⟨s,r,d,a.grow h d s ⟨i,v⟩⟩
  rw [not_nonempty_iff_eq_empty.mp m] at a ⊢
  rw [show whole cl ∅ = ∅ by simp [whole]]
  exact ⟨Subset.rfl,p,a,Along.refl ..⟩

end
end FastLDMI.Blocking.Route.Pipe
