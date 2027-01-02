import NR15.Root.HallRoom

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

theorem Raw.together (s : AllOrNone h T)
    (h₀ : ∀ l ∈ T, ∃ i ∈ V, l ∈ (e i).area ∧ (e i).area ⊆ T) :
    Covered K h T (resident e V T) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|⟨l,z⟩
    · exact covered_nil
    obtain ⟨i,m,g,b⟩ := h₀ _ z
    have a := (r₀.valid _ m).closed
    have p := less_closed s a
    have y : T \ (e i).area ⊂ T :=
      ⟨sdiff_subset,fun t => (mem_sdiff.mp (t z)).2 g⟩
    have r := ih _ y p
    have v : ∀ l ∈ T \ (e i).area, ∃ j ∈ V, l ∈ (e j).area ∧ (e j).area ⊆ T \ (e i).area := by
      intro k u
      obtain ⟨t,n⟩ := mem_sdiff.mp u
      obtain ⟨j,q,c,d⟩ := h₀ _ t
      have e₀ : j ≠ i := fun f => n (f ▸ c)
      have h' := (r₀.split _ (r₀.sub q) _ (r₀.sub m) e₀).resolve_right fun h' =>
        n (((r₀.valid _ q).link (r₀.valid _ m) h'.2.2).1 ▸ c)
      exact ⟨j,q,c,fun _ w => mem_sdiff.mpr ⟨d w,disjoint_left.mp h' w⟩⟩

    have d : Disjoint (e i).area (T \ (e i).area) :=
      disjoint_left.mpr fun _ p u => (mem_sdiff.mp u).2 p
    have z₀ := (r₀.zone m).union (r v) r₀.yard.form a p d
      (fun _ h _ q => r₀.resident_apart h q d) (resident_mono b) (resident_mono sdiff_subset)
    rwa [union_sdiff_of_subset b] at z₀

theorem Raw.broom (g : Light R V (logical K e (incoming e)) H) :
    Broom K h (S \ litAxes V H e) (litAxes V H e ∪ U)
      (resident e V (S \ litAxes V H e)) := by
  refine ⟨r₀.together (less_closed r₀.yard.all (r₀.closed H).2) ?_,
    fun _ m => r₀.resident_on m,?_⟩
  · intro l p
    obtain ⟨s,n⟩ := mem_sdiff.mp p
    obtain ⟨i,y,m⟩ := r₀.covered _ s
    have a : ¬ Awake V H e i := fun d => n (mem_biUnion.mpr ⟨_,lit_iff.mpr ⟨y,d⟩,m⟩)
    exact ⟨i,y,m,fun _ u => mem_sdiff.mpr ⟨r₀.bounded _ y u,disjoint_left.mp (r₀.dark y a) u⟩⟩
  rintro x ⟨i,y,s,m⟩
  refine r₀.blocked g y ?_ m
  intro a
  obtain ⟨l,p⟩ := r₀.nonempty y
  exact (mem_sdiff.mp (s p)).2 (mem_biUnion.mpr ⟨_,lit_iff.mpr ⟨y,a⟩,p⟩)

end NR15.Root.Hall
