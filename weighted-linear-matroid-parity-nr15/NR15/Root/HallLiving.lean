import NR15.Root.HallClear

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


def living (k : I → I) (T : Finset I) (e : ℕ → Role I F) (P V : Finset ℕ) :=
  (retained T e P V).biUnion (reserve k T e)


variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w


theorem Passage.territory : living k₀ T e P V ⊆ T := by
  intro l m
  obtain ⟨i,p,a⟩ := mem_biUnion.mp m
  exact w.stock (mem_retained.mp p).1 a

theorem Passage.territory_all : AllOrNone k₀ (living k₀ T e P V) := by
  intro l m k d
  obtain ⟨i,p,a⟩ := mem_biUnion.mp m
  exact mem_biUnion.mpr ⟨_,p,(w.stored (mem_retained.mp p).1).all _ a _ d⟩

theorem Passage.raw_next : Raw B k₀ ρ (living k₀ T e P V) (U \ coins P V e)
    (survivors T e P R V) (retained T e P V) (current k₀ T e P) := by
  refine ⟨w.route.after.sub w.territory w.territory_all,w.away.mono_left w.territory,
    subset_union_right,w.route.ranks,?_,?_,?_,fun _ => w.retain_valid,?_,?_,
    fun _ p _ q => w.split_next p q,
    fun _ p _ _ _ _ _ _ a _ g => w.first_next p a g,fun _ p _ _ _ _ _ _ => w.base_next p,
    fun _ p _ _ _ a _ => w.second_next p a,w.block_next,fun _ p _ q d _ _ => w.wall_next p q d⟩
  · intro i p n j q
    have y := (mem_sdiff.mpr ⟨p,n⟩)
    rw [kept_sources] at y
    have z := mem_sdiff.mp (mem_sdiff.mp y).1
    exact w.order _ z.1 z.2 _ (mem_retained.mp q).1
  · rw [kept_sources]
    exact fun _ => w.source_next
  · rw [kept_sources]
    exact fun _ => w.units_next
  · intro i p
    rw [w.kept_area p]
    exact subset_biUnion_of_mem _ p
  intro l m
  obtain ⟨i,p,a⟩ := mem_biUnion.mp m
  exact ⟨_,p,by rw [w.kept_area p]; exact a⟩

end NR15.Root.Hall
