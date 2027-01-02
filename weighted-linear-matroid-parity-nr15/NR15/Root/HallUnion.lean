import NR15.Root.HallPane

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

theorem Pane.union (a : Pane K X W A₀) (b : Pane K Z W' B₀) (w : Alt K)
    (d : Disjoint X Z) (g : ∀ x ∈ W, ∀ y ∈ W', Hollow.link K x y = 0)
    (v : W ⊆ W₀) (t : W' ⊆ W₀) : Pane K (X ∪ Z) W₀ (A₀ ∪ B₀) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j s
    rcases mem_union.mp s with e|e
    · exact (a.sub _ e).trans subset_union_left
    exact (b.sub _ e).trans subset_union_right
  · intro l m
    rcases mem_union.mp m with e|e
    · obtain ⟨j,u,y⟩ := a.all _ e
      exact ⟨j,mem_union_left _ u,y⟩
    obtain ⟨j,u,y⟩ := b.all _ e
    exact ⟨j,mem_union_right _ u,y⟩
  · intro i s j m n
    rcases mem_union.mp s with s|s <;> rcases mem_union.mp m with m|m
    · exact a.dis _ s _ m n
    · exact d.mono (a.sub _ s) (b.sub _ m)
    · exact d.symm.mono (b.sub _ s) (a.sub _ m)
    exact b.dis _ s _ m n
  · exact fun j p => (mem_union.mp p).elim (a.flat _) (b.flat _)

  · intro i s j m n x y u z
    rcases mem_union.mp s with s|s <;> rcases mem_union.mp m with m|m
    · exact a.wall _ s _ m n _ _ u z
    · exact g _ (a.span _ s _ u) _ (b.span _ m _ z)
    · rw [Hollow.link,w.skew,← Hollow.link,g _ (a.span _ m _ z) _ (b.span _ s _ u),neg_zero]
    exact b.wall _ s _ m n _ _ u z
  intro i s x y
  rcases mem_union.mp s with p|p
  · exact v (a.span _ p _ y)
  exact t (b.span _ p _ y)

theorem covered_nil : Covered K h ∅ W :=
  fun _ p _ => ⟨∅,(subset_empty.mp p).symm ▸ pane_nil⟩

theorem Covered.union (a : Covered K h S W) (b : Covered K h T W') (w : Alt K)
    (s : AllOrNone h S) (u : AllOrNone h T) (d : Disjoint S T)
    (g : ∀ x ∈ W, ∀ y ∈ W', Hollow.link K x y = 0)
    (v : W ⊆ W₀) (t : W' ⊆ W₀) : Covered K h (S ∪ T) W₀ := by
  intro X p q
  obtain ⟨D,r⟩ := a _ inter_subset_right (restrict_choice s q)
  obtain ⟨E,y⟩ := b _ inter_subset_right (restrict_choice u q)
  have n := r.union y w (d.mono inter_subset_right inter_subset_right) g v t
  rw [← inter_union_distrib_left,inter_eq_left.mpr p] at n
  exact ⟨_,n⟩

end NR15.Root.Hall
