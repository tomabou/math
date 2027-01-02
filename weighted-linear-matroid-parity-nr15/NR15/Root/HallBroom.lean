import NR15.Root.HallLine

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {W W' W₀ : Set (I → F)} {A₀ B₀ : Finset (Cell I F)}

structure Broom (K : Matrix I I F) (h : I → I) (S T : Finset I) (W : Set (I → F)) : Prop where
  squares : Covered K h S W
  on : ∀ x ∈ W, On S x
  silent : Later K W T

theorem reached_broom {L : List (Section I F)}
    (r : Reached K h X f S L T) (w : Yard K h S) :
    ∃ W ⊆ Space K h X f, Broom K h (S \ T) T W := by
  induction r with
  | stop =>
    rw [sdiff_self]
    exact ⟨∅,Set.empty_subset _,covered_nil,by simp,by simp [Later]⟩
  | @head S T b L a s v l t ih =>
    have k := less_closed w.all a.closed
    obtain ⟨W,p,r⟩ := ih (w.sub sdiff_subset k)
    have y : S \ T = b.axes ∪ ((S \ b.axes) \ T) := by
      ext i
      rw [mem_sdiff,mem_union,mem_sdiff,mem_sdiff]
      constructor
      · intro h
        by_cases j : i ∈ b.axes
        · exact .inl j
        exact .inr ⟨⟨h.1,j⟩,h.2⟩
      rintro (d|d)
      · exact ⟨s d,fun m => (mem_sdiff.mp (t.narrow m)).2 d⟩
      exact ⟨d.1.1,d.2⟩

    rw [y]
    have d : Disjoint b.axes ((S \ b.axes) \ T) :=
      disjoint_left.mpr fun _ x n => (mem_sdiff.mp (mem_sdiff.mp n).1).2 x
    refine ⟨extendLine b.W ∪ W,Set.union_subset (line_space v) p,
      (covered_part a (w.sub s a.closed)).union r.squares w.form a.closed
       (less_closed k (reached_closed t k)) d
       (fun _ m _ n => after_cross w.form (line_later l) m ((r.on _ n).mono sdiff_subset))
       Set.subset_union_left Set.subset_union_right,?_,?_⟩
    · rintro x (m|m)
      · exact (line_on a m).mono subset_union_left
      exact (r.on _ m).mono subset_union_right
    rintro x (m|m) i u
    · exact line_later l _ m _ (t.narrow u)
    exact r.silent _ m _ u

end NR15.Root.Hall
