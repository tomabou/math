import FastLDMI.Blocking.Pipe.Gate

/-! Expand a marked path inside one interface, preserving the
global priority over supports and all choices of terminals. -/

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


def Path (A : I → I → K) (S U : Finset I) (x : I → K) (T : Finset I) :=
  ∀ ρ, Climb (tagged S A ρ) U (offer x) T

omit [Fintype I] in
theorem path (o : Tri A) (a : U ⊆ L \ S) (x : I → K) :
    ∃ T, Path A S U x T := by
  obtain ⟨T,g⟩ := climb (o.tagged S 0) U (offer x)
  refine ⟨T,?_⟩
  intro ρ
  generalize offer x = v at *
  induction g with
  | stop t => exact .stop t
  | @step x i t m v ih =>
    refine .step m ?_
    simpa only [tagged,if_neg (mem_sdiff.mp (a m.1)).2] using ih

omit [Fintype I] in
theorem Path.sub (o : Tri A) (e : Path A S U x T) : T ⊆ U :=
  ((e 0).track (o.tagged S 0)).sub

theorem Dye.extend (h : Guide A S L) (a : Dye A S L U p) (u : Blank U p)
    (r : Along (L \ U) p x) (v : Signal L x) (k : Path A S U x T)
    (m : P ⊆ L) (w : Works A S P p y) :
    Works A S (P ∪ T) x y := by
  obtain ⟨ρ,d⟩ := w.choice
  have c := a.clan h u ρ
  have o := h.upper.tagged S ρ
  have b := c.avoid o m d
  have e : P ⊆ L \ U := fun _ v => mem_sdiff.mpr ⟨m v,disjoint_left.mp b v⟩
  have l := k.sub h.upper
  apply Selected.works (ρ:=ρ) h.upper
  exact (Arms.Dag.separate o (b.mono_right l)
    (fun _ v => (c.ratio _ (l v)).sub e) (r.ratio.sub e)).mpr
    ⟨d,c.internal o Subset.rfl e r.ratio v.ord (k ρ)⟩

theorem Dye.inflate (h : Guide A S L) (a : Dye A S L U p) (u : Blank U p)
    (r : Along (L \ U) p x) (v : Signal L x) (k : Path A S U x T)
    (w : Best A S L P p y) :
    Best A S L (P ∪ T) x y := by
  have l := k.sub h.upper
  have d := a.avoid h u w.1 w.2.1
  refine ⟨union_subset w.1 (l.trans (a.sub.trans sdiff_subset)),
    a.extend h u r v k w.1 w.2.1,?_⟩
  intro Q s q
  obtain ⟨f,ρ,t⟩ := a.reduce h u r s q
  have z : Disjoint T (Q \ U) := disjoint_left.mpr
    fun _ p y => (mem_sdiff.mp y).2 (l p)
  have j := w.2.2 _ (sdiff_subset.trans s) f
  simpa only [sdiff_union_inter] using
    j.union ((k ρ).best (h.upper.tagged S ρ) t) (d.mono_right inter_subset_right) z

end
end FastLDMI.Blocking.Route.Pipe
