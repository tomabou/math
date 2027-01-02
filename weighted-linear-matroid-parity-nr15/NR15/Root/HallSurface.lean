import NR15.Root.HallStackUp
import NR15.Root.HallRestart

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


variable {e' : ℕ → Role I F} {q : Section I F}

structure Surface (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (S U : Finset I)
    (R V H : Finset ℕ) (e : ℕ → Role I F) : Prop extends File K h ρ S U R V e where
  bound : Range V e
  exposed : Pipe.Exposed R V (logical K e (incoming e)) H
  awake : ∀ i ∈ V, Awake V H e i

theorem Illuminated.surface (d : Illuminated K h ρ S U R V H e) :
    Surface K h ρ S U R V H e :=
  ⟨d.toFile,d.block,⟨d.light.sub,d.light.base,fun _ p u _ v _ => d.light.quiet _ p u _ v⟩,
    d.awake⟩

variable (w : Surface K h ρ S U R V H e)
include w

theorem Surface.cast (p : ∀ i ∈ R, e' i = e i) : Surface K h ρ S U R V H e' := by
  refine ⟨w.toFile.cast p,w.bound.cast (fun _ u => p _ (w.sub u)),
    exposed_cast w.exposed p w.sub,?_⟩
  intro i d
  obtain ⟨j,y,t⟩ := w.awake i d
  exact ⟨j,y,by rw [p _ (w.sub d),p _ (w.sub (mem_inter.mp y).1)]; exact t⟩

theorem Surface.extend (v₀ : Spike K h ρ S U R V J e q) :
    Surface K h ρ (S ∪ q.axes) U (R ∪ J) (V ∪ J) (H ∪ J) e := by
  refine ⟨v₀.full,v₀.range,v₀.exposed w.exposed,?_⟩
  intro i d
  rcases mem_union.mp d with y|y
  · obtain ⟨j,a,u⟩ := w.awake _ y
    exact ⟨j,inter_subset_inter subset_union_left subset_union_left a,u⟩
  exact ⟨i,mem_inter.mpr ⟨mem_union_right _ y,mem_union_right _ y⟩,rfl⟩

theorem Surface.finish (f : V ∩ H = ∅) : S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro l d
  obtain ⟨i,b,_⟩ := w.covered l d
  obtain ⟨j,y,_⟩ := w.awake i b
  simp [f] at y

end NR15.Root.Hall
