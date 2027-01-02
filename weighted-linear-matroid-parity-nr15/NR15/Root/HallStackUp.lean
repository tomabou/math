import NR15.Root.HallSpike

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

variable {k₀ d₀ : I → I} {i₀ j₀ p₀ q₀ : I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}


variable {e' : ℕ → Role I F} {q : Section I F}

variable (w : Spike K h ρ S U R V J e q)
include w

theorem Spike.full :
    File K h ρ (S ∪ q.axes) U (R ∪ J) (V ∪ J) e := by
  have b := w.file
  have c := w.pack
  refine ⟨w.yard,w.apart,union_subset_union b.sub (Subset.refl _),b.rank,?_,
    fun _ d => b.source _ (w.units.subset d),?_,fun i d =>
      (mem_union.mp d).elim (b.valid i) (c.valid i),?_,?_,?_,?_,?_,?_,?_⟩
  · intro i d n j p
    obtain ⟨y,u⟩ := mem_sdiff.mp (w.units.subset (mem_sdiff.mpr ⟨d,n⟩))
    exact (mem_union.mp p).elim (b.order _ y u j) (w.order _ y j)
  · intro l d
    obtain ⟨i,y,t⟩ := b.units l d
    exact ⟨_,w.units.symm.subset y,t⟩
  · intro i d
    rcases mem_union.mp d with d|d
    · exact (b.bounded _ d).trans subset_union_left
    rw [c.area d]; exact subset_union_right
  · intro l d
    rcases mem_union.mp d with d|d
    · obtain ⟨i,m,t⟩ := b.covered _ d
      exact ⟨_,mem_union_left _ m,t⟩
    obtain ⟨i,m⟩ := c.some
    exact ⟨_,mem_union_right _ m,by rw [c.area m];exact d⟩
  · intro i d j f n
    rcases mem_union.mp d with d|d <;> rcases mem_union.mp f with f|f
    · exact (b.split _ d _ f n).imp_right (fun y =>
        ⟨mem_union_left _ y.1,mem_union_left _ y.2.1,y.2.2⟩)
    · exact .inl (w.cut d f)
    · exact .inl (w.cut f d).symm
    exact .inr ⟨mem_union_right _ d,mem_union_right _ f,(c.region _ d).trans (c.region _ f).symm⟩

  · intro i d j f n t x u l g
    rcases mem_union.mp d with d|d <;> rcases mem_union.mp f with f|f
    · exact b.later _ d _ f n t _ u _ g
    · exact w.wall _ d _ u _ (by rw [← c.area f]; exact g)
    · exact ((w.order _ (b.sub f) _ d).not_ge n.le).elim
    rw [c.area f,c.area d] at t
    rw [c.area f] at g
    exact (disjoint_left.mp t g g).elim
  · intro i d T l g L u N z x y
    rcases mem_union.mp d with d|d
    · obtain ⟨j,a,s⟩ := b.first _ d _ _ _ _ _ _ z x y
      exact ⟨_,mem_union_left _ a,s⟩
    obtain ⟨j,a,s⟩ := c.first _ d _ _ _ _ _ _ z x y
    exact ⟨_,mem_union_right _ a,s⟩
  · intro i d T l g L u N z
    rcases mem_union.mp d with d|d
    · obtain ⟨j,a,s⟩ := b.base _ d _ _ _ _ _ _ z
      exact ⟨_,mem_union_left _ a,s⟩
    obtain ⟨j,a,s⟩ := c.base _ d _ _ _ _ _ _ z
    exact ⟨_,mem_union_right _ a,s⟩
  intro i d T l m z r y u
  rcases mem_union.mp d with d|d
  · obtain ⟨j,a,s⟩ := b.second _ d _ _ _ z r y u
    exact ⟨_,mem_union_left _ a,s⟩
  obtain ⟨j,a,s⟩ := c.second _ d _ _ _ z r y u
  exact ⟨_,mem_union_right _ a,s⟩

end NR15.Root.Hall
