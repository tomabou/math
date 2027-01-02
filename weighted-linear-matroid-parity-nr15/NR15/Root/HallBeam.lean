import NR15.Root.PipeMoves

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

open Pipe
variable {r₀ : ℕ → ℕ}
variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w

variable (s : Light R V (logical K e (incoming e)) H)
include s

theorem Passage.exposed :
    Exposed (survivors T e P R V) (retained T e P V) (afterTable B k₀ T e P)
      (survivors T e P R V ∩ H) := by
  refine ⟨inter_subset_left,?_,?_⟩
  · intro i p
    refine mem_inter.mpr ⟨(mem_sdiff.mp p).1,?_⟩
    rw [kept_sources] at p
    exact s.base (mem_sdiff.mp p).1
  intro j n z i p _
  have y : j ∉ H := fun a => z (mem_inter.mpr ⟨mem_union_right _ n,a⟩)
  have t₀ := s.active w.dag w.best.sub w.best.ok
  have f := (s.turn w.turn t₀).2.quiet j (mem_retained.mp n).1 y
  have f₀ : Vanish P (redirected K T e P V j) := fun _ z => f _ (t₀ z)
  rw [afterTable,w.entry (mem_inter.mp p).1 n,act,f _ (mem_inter.mp p).2,f₀.right,sub_self]

omit w s in
theorem survivor_cols :
    retained T e P V ∩ (survivors T e P R V ∩ H) = retained T e P V ∩ H := by
  ext i
  simp only [mem_inter,survivors,mem_union]
  tauto

theorem Passage.lights_next
    (p : Spark (survivors T e P R V ∩ H) (retained T e P V ∩ H) (afterTable B k₀ T e P) J) :
    Fired B k₀ T e P R V J := by
  exact (w.exposed s).spark (by rwa [survivor_cols])

theorem Passage.spark_project
    (p : Spark (survivors T e P R V ∩ H) (retained T e P V ∩ H) (afterTable B k₀ T e P) J)
    (m : i ∈ J) :
    Project V (redirected K T e P V) (terminal K e (t true)) (terminal K e (t false))
      P i (echo K e t P i) :=
  w.trace s (mem_inter.mp (p.sub m)).1 (w.fired s (w.lights_next s p) m)

end NR15.Root.Hall
