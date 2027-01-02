import NR15.Root.HallSourcePost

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

variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w


theorem Passage.kept_source (p : i ∈ (R \ V) \ P)
    (q : j ∈ survivors T e P R V) (n : i ≠ j) :
    Disjoint (current k₀ T e P i).area (current k₀ T e P j).area := by
  have x := source_post (w:=w.toFile) w.best.sub p
  obtain ⟨m,a⟩ := mem_sdiff.mp (mem_sdiff.mp p).1
  rw [current_free x.1]
  rcases mem_union.mp q with y|y
  · rw [current_free (source_post (w:=w.toFile) w.best.sub y).1]
    exact (w.split _ m _ (mem_sdiff.mp (mem_sdiff.mp y).1).1 n).resolve_right fun r => a r.1
  rw [w.kept_area y,(w.tag (mem_sdiff.mp p).1).1,disjoint_singleton_left]
  exact fun r => disjoint_left.mp w.away (w.stock (mem_retained.mp y).1 r) x.2

theorem Passage.split_next (p : i ∈ survivors T e P R V)
    (q : j ∈ survivors T e P R V) (n : i ≠ j) :
    Disjoint (current k₀ T e P i).area (current k₀ T e P j).area ∨
    i ∈ retained T e P V ∧ j ∈ retained T e P V ∧
    (current k₀ T e P i).region = (current k₀ T e P j).region := by
  rcases mem_union.mp p with a|a
  · exact .inl (w.kept_source a q n)
  rcases mem_union.mp q with b|b
  · exact .inl (w.kept_source b p n.symm).symm
  rcases w.equalArea (w.sub (mem_retained.mp a).1) (w.sub (mem_retained.mp b).1) with t|t
  · exact .inl ((w.old_sep a b).mpr t)
  exact .inr ⟨a,b,w.section_next a b n t⟩

theorem Passage.saved (p : i ∈ survivors T e P R V) :
    i ∈ R ∧ Safe e P V i ∧ out e i ∈ Z := by
  rcases mem_union.mp p with a|a
  · have x := source_post (w:=w.toFile) w.best.sub a
    have y := (mem_sdiff.mp (mem_sdiff.mp a).1).1
    exact ⟨y,w.free_safe y x.1,w.singles x.2⟩
  have y := (mem_retained.mp a).1
  exact ⟨w.sub y,w.retain_safe a,w.support (w.stock y (w.kept a))⟩

end NR15.Root.Hall
