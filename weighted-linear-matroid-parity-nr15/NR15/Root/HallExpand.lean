import NR15.Root.HallOriginal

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

variable (w : Crossing K B h k₀ ρ d₀ S X T Q Z)
include w

theorem Crossing.union :
    ((removed h d₀ (X ∩ Q) Z).biUnion fun i => {d₀ i,i}) ∪
      original h d₀ S (X ∩ Q) Z = (X ∩ Q) ∪ Z := by
  ext i
  constructor
  · intro m
    rcases mem_union.mp m with p|p
    · obtain ⟨j,t,b⟩ := mem_biUnion.mp p
      obtain ⟨a,_,v⟩ := mem_filter.mp t
      rcases mem_insert.mp b with rfl|r
      · exact mem_union_right _ v
      rw [mem_singleton.mp r]
      exact mem_union_left _ a
    rcases mem_union.mp p with h|h
    · exact mem_union_left _ (mem_sdiff.mp h).1
    exact mem_union_right _ (mem_inter.mp h).1
  intro m
  rcases mem_union.mp m with p|p
  · by_cases a : i ∈ removed h d₀ (X ∩ Q) Z
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_,a,by simp⟩)
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨p,a⟩))
  rcases w.upper w.closed (w.extra.1 p) with y|⟨j,t,u,rfl⟩
  · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨p,w.part y⟩))
  exact mem_union_left _ (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨t,u,p⟩,mem_insert_self ..⟩)

theorem Crossing.expand :
    Expand K ((removed h d₀ (X ∩ Q) Z).image d₀)
      (original h d₀ S (X ∩ Q) Z) ((X ∩ Q) ∪ Z) := by
  rw [← w.union]
  refine expand_by _ _ ?_ ?_ ?_
  · intro i m
    obtain ⟨p,a,_⟩ := mem_filter.mp m
    exact (w.fork _ (mem_inter.mp p).1 a).1
  · intro i m
    obtain ⟨p,a,_⟩ := mem_filter.mp m
    refine disjoint_left.mpr ?_
    intro k t v
    rcases mem_insert.mp t with rfl|r
    · exact (w.fork _ (mem_inter.mp p).1 a).2 (w.part (w.original_sub v))
    rw [mem_singleton.mp r] at v
    rcases mem_union.mp v with y|y
    · exact (mem_sdiff.mp y).2 m
    exact disjoint_left.mp w.separate (mem_inter.mp p).1 (w.post (mem_inter.mp y).1)
  intro i m j y n
  obtain ⟨p,a,_⟩ := mem_filter.mp m
  obtain ⟨q,b,_⟩ := mem_filter.mp y
  have r := (mem_inter.mp p).1
  have t := (mem_inter.mp q).1
  have o : d₀ i ≠ d₀ j := fun h => n (w.socket_inj r a t b h)
  have z : i ≠ d₀ j := fun h => (w.fork _ t b).2 (h ▸ w.inside r)
  have u : d₀ i ≠ j := fun h => (w.fork _ r a).2 (h.symm ▸ w.inside t)
  simp [disjoint_left,n,z,u,o]

end NR15.Root.Hall
