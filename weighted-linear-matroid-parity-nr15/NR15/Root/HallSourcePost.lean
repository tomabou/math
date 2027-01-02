import NR15.Root.HallSectionPost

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


theorem kept_sources :
    survivors T e P R V \ retained T e P V = (R \ V) \ P := by
  ext i
  constructor
  · intro m
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    exact (mem_union.mp a).resolve_right b
  intro m
  exact mem_sdiff.mpr ⟨mem_union_left _ m,fun t =>
    (mem_sdiff.mp (mem_sdiff.mp m).1).2 (mem_retained.mp t).1⟩

theorem source_post {w : File K h ρ S U R V e} (u : P ⊆ R)
    (p : i ∈ (R \ V) \ P) :
    Free e P i ∧ out e i ∈ U \ coins P V e := by
  obtain ⟨m,d⟩ := mem_sdiff.mp p
  obtain ⟨r,v⟩ := mem_sdiff.mp m
  refine ⟨fun j q => (w.equalArea r (u q)).resolve_right ?_,
    mem_sdiff.mpr ⟨(w.tag m).2.1,?_⟩⟩
  · intro b
    exact d (((w.same r (u q) b).resolve_right fun t => v t.1).symm ▸ q)
  intro b
  obtain ⟨j,t,g⟩ := mem_image.mp b
  have k := (sdiff_subset_sdiff u (Subset.refl V)) t
  have a : j = i := w.distinct_coins (Subset.refl (R \ V)) k m g
  exact d (a ▸ (mem_sdiff.mp t).1)


variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w


theorem Passage.source_next (p : i ∈ (R \ V) \ P) :
    ∃ l ∈ U \ coins P V e, current k₀ T e P i = .source l := by
  obtain ⟨a,b⟩ := source_post (w:=w.toFile) w.best.sub p
  obtain ⟨l,_,z⟩ := w.source _ (mem_sdiff.mp p).1
  refine ⟨_,b,?_⟩
  rw [current_free a,out,z]
  rfl

theorem Passage.units_next (p : l ∈ U \ coins P V e) :
    ∃ i ∈ (R \ V) \ P, current k₀ T e P i = .source l := by
  obtain ⟨u,d⟩ := mem_sdiff.mp p
  obtain ⟨i,q,z⟩ := w.units _ u
  have x : i ∈ (R \ V) \ P := mem_sdiff.mpr ⟨q,fun r =>
    d (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨r,(mem_sdiff.mp q).2⟩,by rw [out,z]; rfl⟩)⟩
  exact ⟨_,x,(current_free (source_post (w:=w.toFile) w.best.sub x).1).trans z⟩

end NR15.Root.Hall
