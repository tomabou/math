import FastLDMI.Blocking.Pipe.Tint

/-! The internal support is forced by priority, independently
of the other endpoint. This permits deferring path recovery. -/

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


theorem Dye.fixed (h : Guide A S L) (a : Dye A S L U p) (u : Blank U p)
    (r : Along (L \ U) p x) (v : Signal L x) (k : Path A S U x T)
    (q : Best A S L P x y) :
    P ∩ U = T := by
  obtain ⟨d,ρ,z⟩ := a.reduce h u r q.1 q.2.1
  have e := k.sub h.upper
  have t : P \ U ⊆ L := sdiff_subset.trans q.1
  have m := union_subset t (e.trans (a.sub.trans sdiff_subset))
  have b := a.extend h u r v k t d
  have g : Disjoint T (P \ U) := disjoint_left.mpr fun _ l n => (mem_sdiff.mp n).2 (e l)
  have w : Beats (P \ U ∪ T) P := by
    have c : Disjoint (P \ U) (P ∩ U) :=
      disjoint_left.mpr fun _ m n => (mem_sdiff.mp m).2 (mem_inter.mp n).2
    simpa only [sdiff_union_inter] using
      (Beats.refl _).union ((k ρ).best (h.upper.tagged S ρ) z) c g
  have f := beat_equal (q.2.2 _ m b) w
  ext i
  exact ⟨fun l => (mem_union.mp (f ▸ (mem_inter.mp l).1 : i ∈ P \ U ∪ T)).resolve_left
      (fun j => (mem_sdiff.mp j).2 (mem_inter.mp l).2),
    fun l => mem_inter.mpr ⟨(subset_of_eq f.symm) (mem_union_right _ l),e l⟩⟩

theorem Dye.compress (h : Guide A S L) (a : Dye A S L U p) (u : Blank U p)
    (r : Along (L \ U) p x) (v : Signal L x)
    (w : Best A S L P x y) :
    Best A S L (P \ U) p y := by
  obtain ⟨f,_,_⟩ := a.reduce h u r w.1 w.2.1
  refine ⟨sdiff_subset.trans w.1,f,?_⟩
  intro Q m q
  obtain ⟨T,k⟩ := path h.upper a.sub x
  have l := k.sub h.upper
  have d := a.avoid h u m q
  have best := w.2.2 _ (union_subset m (l.trans (a.sub.trans sdiff_subset)))
    (a.extend h u r v k m q)
  intro i o n
  obtain ⟨j,t,e,b⟩ := best i (mem_union_left _ o)
    (fun g => n (mem_sdiff.mpr ⟨g,disjoint_left.mp d o⟩))
  have g : j ∉ U := fun u₀ => e (mem_union_right _
    (show j ∈ T by rw [←a.fixed h u r v k w];exact mem_inter.mpr ⟨t,u₀⟩))
  exact ⟨j,mem_sdiff.mpr ⟨t,g⟩,fun y => e (mem_union_left _ y),b⟩

theorem Dye.replace (h : Guide A S L) (a : Dye A S L U p)
    (r : Along (L \ U) p x) (v : Signal L x)
    (s : Along (L \ U) p z) (m : Signal L z)
    (g : ∀ i ∈ L \ U, y i = w i)
    (k : Path A S U z T) (q : Best A S L P x y) :
    Best A S L (P \ U ∪ T) z w :=
  a.preserve h s g (a.clear.inflate h (Blank.clear _ _) s.unmask m k
    (a.clear.compress h (Blank.clear _ _) r.unmask v q))

end
end FastLDMI.Blocking.Route.Pipe
