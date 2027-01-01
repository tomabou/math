import FastLDMI.Blocking.Pipe.Slide

/-! A terminal paired with a member of a color is insensitive to
all changes on internal rows. -/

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

open Arms Arms.Restore


theorem Dye.shift (h : Guide A S L) (a : Dye A S L U p)
    (r : Along (L \ U) p x) (v : ∀ i ∈ L \ U, y i = w i)
    (l : P ⊆ L) (q : Works A S P x y) :
    Works A S P x w := by
  obtain ⟨ρ,f⟩ := q.choice
  have o := h.upper.tagged S ρ
  have c := a.clear.clan h (Blank.clear _ _) ρ
  have d : Disjoint (P \ U) (P ∩ U) := disjoint_left.mpr
    fun _ z g => (mem_sdiff.mp z).2 (mem_inter.mp g).2
  have e := sdiff_subset_sdiff l (Subset.rfl (s:=U))
  have b (y : Col I K) := Arms.Dag.separate (y:=y) o d
    (fun i m => (c.ratio i (mem_inter.mp m).2).sub e) (r.unmask.ratio.sub e)
  apply Selected.works (ρ:=ρ) h.upper
  unfold Selected at f ⊢
  rw [←sdiff_union_inter P U] at f ⊢
  obtain ⟨t,g⟩ := (b (y:=offer y)).mp f
  exact (b (y:=offer w)).mpr
    ⟨(t.rev.side (z:=offer w) rfl rfl (fun _ k => v _ (e k))).rev,g⟩

theorem Dye.preserve (h : Guide A S L) (a : Dye A S L U p)
    (r : Along (L \ U) p x) (v : ∀ i ∈ L \ U, y i = w i)
    (q : Best A S L P x y) :
    Best A S L P x w :=
  ⟨q.1,a.shift h r v q.1 q.2.1,
    fun _ m u => q.2.2 _ m (a.shift h r (fun _ p => (v _ p).symm) m u)⟩

omit [Fintype I] in
theorem beat_equal (a : Beats P Q) (b : Beats Q P) : P = Q := by
  by_contra m
  have v : (P ∆ Q).Nonempty := by
    by_contra e
    have k := not_nonempty_iff_eq_empty.mp e
    exact m (symmDiff_eq_bot.mp k)
  let i := (P ∆ Q).max' v
  have t : i ∈ P ∆ Q := max'_mem _ v
  rcases mem_symmDiff.mp t with ⟨x,y⟩|⟨x,y⟩
  · obtain ⟨j,f,g,e⟩ := b i x y
    exact e.not_ge (le_max' _ _ (mem_symmDiff.mpr (.inr ⟨f,g⟩)))
  obtain ⟨j,f,g,e⟩ := a i x y
  exact e.not_ge (le_max' _ _ (mem_symmDiff.mpr (.inl ⟨f,g⟩)))

theorem best_equal (a : Best A S L P x y) (b : Best A S L Q x y) : P = Q :=
  beat_equal (a.2.2 _ b.1 b.2.1) (b.2.2 _ a.1 a.2.1)

end
end FastLDMI.Blocking.Route.Pipe
