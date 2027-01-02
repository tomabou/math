import NR15.Root.HallParts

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

variable {E J D H : Finset ℕ} (y₀ : File K h ρ S U R V e)
include y₀

theorem File.union_eq (s : P ⊆ R) (p : Proper h P V e Y) :
    Bay.whole P Y t = attempt ((P ∩ V).biUnion Y) (coins P V e) t := by
  have d : (P \ V).biUnion Y = coins P V e := by
    ext x
    rw [mem_biUnion,coins,mem_image]
    apply exists_congr
    intro i
    refine and_congr_right fun m => ?_
    rw [p.source _ m,y₀.zone_source (sdiff_subset_sdiff s (Subset.refl _) m),mem_singleton,eq_comm]
  rw [attempt,← d,← union_biUnion,union_comm (P ∩ V),sdiff_union_inter,Bay.whole]

theorem File.piece (d : Separated e P) (p : Proper h P V e Y)
    (q : i ∈ P ∩ V) : ((P ∩ V).biUnion Y) ∩ (e i).area = Y i := by
  ext l
  constructor
  · intro m
    obtain ⟨j,r,y⟩ := mem_biUnion.mp (mem_inter.mp m).1
    by_cases b : i = j
    · exact b.symm ▸ y
    exact False.elim (disjoint_left.mp (d _ (mem_inter.mp q).1 _ (mem_inter.mp r).1 b)
      (mem_inter.mp m).2 ((p.live _ r).1 y))
  intro m
  exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨_,q,m⟩,(p.live _ q).1 m⟩

theorem File.valid_pieces (d : Separated e P) (p : Proper h P V e Y) :
    (P ∩ V).biUnion Y ⊆ S ∧ Path.Choice h id ((P ∩ V).biUnion Y) := by
  constructor
  · intro i m
    obtain ⟨_,r,y⟩ := mem_biUnion.mp m
    exact y₀.bounded _ (mem_inter.mp r).2 ((p.live _ r).1 y)
  intro i m
  obtain ⟨j,r,y⟩ := mem_biUnion.mp m
  obtain ⟨x,u,t,b⟩ := (p.live _ r).2.1 i y
  refine ⟨x,u,t,fun k z => ?_⟩
  have st := (y₀.valid _ (mem_inter.mp r).2).closed i ((p.live _ r).1 y) k z
  rw [← b k z,← y₀.piece d p r,mem_inter,and_iff_left st]

end NR15.Root.Hall
