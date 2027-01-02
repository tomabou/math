import NR15.Root.HallLit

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

variable (r₀ : Raw K h ρ S U R V e)
include r₀

omit r₀ in
theorem Range.restrict (g : Range V e) (s : D ⊆ V) : Range D e :=
  ⟨fun _ m _ n _ t => g.interval _ (s m) _ (s n) _ (s t),
    fun _ m _ n => g.unique _ (s m) _ (s n),
    fun _ m => g.localAt _ (s m)⟩

theorem Raw.visible (g : Light R V (logical K e (incoming e)) H) :
    Light (R \ V ∪ litSlots V H e) (litSlots V H e) (logical K e (incoming e)) H := by
  refine ⟨?_,by rw [(r₀.close H).2.2]; exact g.base,
    fun _ m => g.quiet _ (lit_iff.mp m).1,?_⟩
  · intro i p
    by_cases a : i ∈ V
    · exact mem_union_right _ (lit_iff.mpr ⟨a,i,mem_inter.mpr ⟨a,p⟩,rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨g.sub p,a⟩)
  intro i m
  exact g.lit _ (mem_inter.mpr ⟨(lit_iff.mp (mem_inter.mp m).1).1,(mem_inter.mp m).2⟩)

theorem Raw.sep (g : ¬ Awake V H e i) (m : i ∈ V) (u : j ∈ H) (h : H ⊆ R) :
    Disjoint (e i).area (e j).area := by
  have r : i ≠ j := fun n => g ⟨i,mem_inter.mpr ⟨m,n.symm ▸ u⟩,rfl⟩
  rcases r₀.split _ (r₀.sub m) _ (h u) r with t|⟨a,b,t⟩
  · exact t
  exact False.elim (g ⟨j,mem_inter.mpr ⟨b,u⟩,((r₀.valid _ a).link (r₀.valid _ b) t).1⟩)

end NR15.Root.Hall
