import NR15.Root.HallOk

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

def pieces (P V : Finset ℕ) (e : ℕ → Role I F) := (P ∩ V).biUnion (chosen e)
def coins (P V : Finset ℕ) (e : ℕ → Role I F) := (P \ V).image (out e)
def attempt (X Q : Finset I) (t : Bool → I) := (X ∪ Q) ∪ univ.image t

include y₀

theorem File.tag (m : i ∈ R \ V) :
    (e i).area = {out e i} ∧ out e i ∈ U ∧ chosen e i = {out e i} := by
  obtain ⟨l,u,d⟩ := y₀.source i m
  rw [chosen,out,d]
  exact ⟨rfl,u,rfl⟩

theorem File.source_area (m : i ∈ R \ V) : (e i).area ⊆ U := by
  obtain ⟨g,s,_⟩ := y₀.tag m
  rw [g,singleton_subset_iff]; exact s

theorem File.distinct_coins (m : D ⊆ R \ V) : Set.InjOn (out e) D := by
  intro i p j q z
  exact (y₀.same (mem_sdiff.mp (m p)).1 (mem_sdiff.mp (m q)).1 (by
    rw [(y₀.tag (m p)).1,(y₀.tag (m q)).1,z])).resolve_right
      fun u => (mem_sdiff.mp (m p)).2 u.1

theorem File.hold (s : P ⊆ R) :
    coins P V e ⊆ U ∧ (coins P V e).card = (P \ V).card := by
  have m := sdiff_subset_sdiff s (Subset.refl V)
  refine ⟨?_,card_image_iff.mpr (y₀.distinct_coins m)⟩
  intro l p
  obtain ⟨i,d,rfl⟩ := mem_image.mp p
  exact (y₀.tag (m d)).2.1

theorem File.treat (s : Q ⊆ U) :
    ∃ D ⊆ R \ V, D.image (out e) = Q ∧ D.card = Q.card := by
  let D := (R \ V).filter (fun i => out e i ∈ Q)
  have a : D ⊆ R \ V := filter_subset _ _
  have u : D.image (out e) = Q := by
    ext x
    constructor
    · intro p
      obtain ⟨i,m,rfl⟩ := mem_image.mp p
      exact (mem_filter.mp m).2
    intro m
    obtain ⟨i,y,z⟩ := y₀.units x (s m)
    have r : out e i = x := by rw [out,z]; rfl
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨y,by rw [r]; exact m⟩,r⟩
  exact ⟨D,a,u,((card_image_iff.mpr (y₀.distinct_coins a)).symm.trans (congrArg card u))⟩

end NR15.Root.Hall
