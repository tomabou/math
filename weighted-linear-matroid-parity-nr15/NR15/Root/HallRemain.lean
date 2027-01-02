import NR15.Root.HallSilence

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
    {x y g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} 

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {W : ℕ → Finset I} {f₀ : ℕ → I → F}
variable (u : Channel K h S V H e J Y f₀) (z : Casts K h J Y f₀ W)

include u z

theorem Channel.remainder (g : l ∈ S ∪ pending J Y)
    (n : l ∉ S \ litAxes V H e ∪ cleared J Y W) :
    l ∈ litAxes V H e ∪ pending J W := by
  rcases mem_union.mp g with p|p
  · exact mem_union_left _ (by_contra fun m =>
      n (mem_union_left _ (mem_sdiff.mpr ⟨p,m⟩)))
  obtain ⟨j,d,t⟩ := mem_biUnion.mp p
  by_cases q : l ∈ W j
  · exact mem_union_right _ (mem_biUnion.mpr ⟨_,d,q⟩)
  exact False.elim (n (mem_union_right _ (mem_biUnion.mpr ⟨_,d,mem_sdiff.mpr ⟨t,q⟩⟩)))

theorem Channel.final_sub (r₀ : Raw K h ρ S U R V e) :
    litAxes V H e ∪ pending J W ⊆ S ∪ pending J Y := by
  refine union_subset_union (r₀.closed H).1 ?_
  intro l m
  obtain ⟨j,d,t⟩ := mem_biUnion.mp m
  exact mem_biUnion.mpr ⟨_,d,z.sub d t⟩

theorem Channel.remain (r₀ : Raw K h ρ S U R V e)
    (g : Light R V (logical K e (incoming e)) H)
    (a : Yard K h (S ∪ pending J Y)) (d : Disjoint (S ∪ pending J Y) U)
    (x₀ : X ⊆ S ∪ pending J Y) (x₁ : Path.Choice h id X)
    (y : Q ⊆ U) (n : Nonsingular K (X ∪ Q)) :
    X ⊆ litAxes V H e ∪ pending J W := by
  have x : (X ∪ Q) ∩ (S ∪ pending J Y) = X := Flag.inter_eq x₀ y d
  have s : S \ litAxes V H e ∪ cleared J Y W ⊆ S ∪ pending J Y := by
    refine union_subset_union sdiff_subset ?_
    intro l m
    obtain ⟨j,h,b⟩ := mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨j,h,(mem_sdiff.mp b).1⟩
  have v := (u.combine z r₀ g).empty a s
    (full_union (less_closed r₀.yard.all (r₀.closed H).2) (u.still z (Subset.refl J)))
    (union_subset_union x₀ y) (by rw [x]; exact x₁) (by
      intro l m x p
      apply u.keep z r₀ g p
      rcases mem_union.mp m with b|b
      · rcases mem_union.mp (u.remainder z (mem_sdiff.mp b).1 (mem_sdiff.mp b).2) with t|t
        · exact mem_union_left _ (mem_union_left _ t)
        exact mem_union_right _ t
      exact mem_union_left _ (mem_union_right _ b)) n
  exact fun _ m => u.remainder z (x₀ m) (disjoint_left.mp v (mem_union_left _ m))

end NR15.Root.Hall
