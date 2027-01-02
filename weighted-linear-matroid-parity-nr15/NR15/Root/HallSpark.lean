import NR15.Root.HallEntry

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


/-- Forward sweep against the strict upper triangle only. -/
structure Spark (R V : Finset ℕ) (A : Columns F) (H : Finset ℕ) : Prop where
  sub : H ⊆ R
  source : R \ V ⊆ H
  lit : ∀ j ∈ V, j ∈ H ↔ ∃ i ∈ H, i < j ∧ A j i ≠ 0

theorem Spark.light (g : Spark R V A H)
    (z : ∀ j ∈ V, ∀ i ∈ H, j ≤ i → A j i = 0) : Light R V A H := by
  refine ⟨g.sub,g.source,?_,?_⟩
  · intro j m n i p
    rcases lt_or_ge i j with y|y
    · exact by_contra fun c => n ((g.lit _ m).mpr ⟨_,p,y,c⟩)
    exact z _ m _ p y
  intro j q
  obtain ⟨i,p,_,a⟩ := (g.lit _ (mem_inter.mp q).1).mp (mem_inter.mp q).2
  exact ⟨_,p,a⟩

def afterTable (B : Matrix I I F) (k : I → I) (T : Finset I)
    (e : ℕ → Role I F) (P : Finset ℕ) :=
  logical B (current k T e P) (incoming (current k T e P))

def Fired (B : Matrix I I F) (k : I → I) (T : Finset I)
    (e : ℕ → Role I F) (P R V H : Finset ℕ) :=
  Spark (survivors T e P R V) (retained T e P V) (afterTable B k T e P) H

def seen (K : Matrix I I F) (T : Finset I) (e : ℕ → Role I F)
    (t : Bool → I) (P R V : Finset ℕ) :=
  arrived K R V e t P (redirected K T e P V)


variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w


theorem Passage.trace (s : Light R V (logical K e (incoming e)) H)
    (p : i ∈ survivors T e P R V) (r : seen K T e t P R V i) :
    Project V (redirected K T e P V) (terminal K e (t true)) (terminal K e (t false))
      P i (echo K e t P i) := by
  obtain ⟨x,y,z⟩ := w.saved p
  exact (w.turn.switch.project w.best.sub x).mpr
    (w.transfer (w.motion s) w.flush r y z)

theorem Passage.fired (s : Light R V (logical K e (incoming e)) H)
    (g : Fired B k₀ T e P R V J) (m : i ∈ J) : seen K T e t P R V i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have u := g.sub m
    rcases mem_union.mp u with p|p
    · exact .source (w.saved u).1 (w.skip u) (mem_sdiff.mp (mem_sdiff.mp p).1).2
    obtain ⟨j,y,d,a⟩ := (g.lit _ p).mp m
    have r := ih j d y
    exact Reach.next r (w.saved u).1 (w.skip u) (mem_retained.mp p).1 (w.trace s (g.sub y) r)
      (fun z => a ((w.entry (g.sub y) p).trans z))

end NR15.Root.Hall
