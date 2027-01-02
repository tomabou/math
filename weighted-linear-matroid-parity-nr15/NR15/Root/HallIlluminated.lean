import NR15.Root.HallSpark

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


structure Illuminated (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (S U : Finset I)
    (R V H : Finset ℕ) (e : ℕ → Role I F) : Prop extends File K h ρ S U R V e where
  block : Range V e
  light : Light R V (logical K e (incoming e)) H
  awake : ∀ i ∈ V, Awake V H e i

theorem Raw.illuminated (r : Raw K h ρ S U R V e)
    (g : Light R V (logical K e (incoming e)) H)
    (dag : Triangle H (V ∩ H) (logical K e (incoming e))) :
    Illuminated K h ρ (litAxes V H e) U (R \ V ∪ litSlots V H e) (litSlots V H e) H e := by
  refine ⟨r.file g dag,r.block.restrict (fun _ m => (lit_iff.mp m).1),r.visible g,?_⟩
  intro i m
  obtain ⟨q,j,y,d⟩ := lit_iff.mp m
  exact ⟨j,mem_inter.mpr ⟨lit_iff.mpr ⟨(mem_inter.mp y).1,j,y,rfl⟩,(mem_inter.mp y).2⟩,d⟩

def liveNext (k : I → I) (T : Finset I) (e : ℕ → Role I F) (P V J : Finset ℕ) :=
  litSlots (retained T e P V) J (current k T e P)

def axesNext (k : I → I) (T : Finset I) (e : ℕ → Role I F) (P V J : Finset ℕ) :=
  litAxes (retained T e P V) J (current k T e P)

def rowsNext (k : I → I) (T : Finset I) (e : ℕ → Role I F) (P R V J : Finset ℕ) :=
  ((R \ V) \ P) ∪ liveNext k T e P V J


variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w


theorem Passage.lights (s : Light R V (logical K e (incoming e)) H)
    (g : Fired B k₀ T e P R V J) :
    Light (survivors T e P R V) (retained T e P V) (afterTable B k₀ T e P) J ∧
    Triangle J (retained T e P V ∩ J) (afterTable B k₀ T e P) := by
  have z : ∀ j ∈ retained T e P V, ∀ i ∈ J, j ≤ i → afterTable B k₀ T e P j i = 0 := by
    intro j q i p d
    have r := w.fired s g p
    exact (w.entry (g.sub p) q).trans ((w.motion s).forward.stays_zero w.best.sub r
      (w.trace s (g.sub p) r) (fun k m n =>
        turns w.turn w.dag _ (mem_retained.mp q).1 _ m (d.trans n)))
  exact ⟨g.light z,fun _ m => z _ (mem_inter.mp m).1⟩

theorem Passage.lit (s : Light R V (logical K e (incoming e)) H)
    (g : Fired B k₀ T e P R V J) :
    Illuminated B k₀ ρ (axesNext k₀ T e P V J) (U \ coins P V e)
      (rowsNext k₀ T e P R V J) (liveNext k₀ T e P V J) J (current k₀ T e P) := by
  obtain ⟨b,d⟩ := w.lights s g
  have c := w.raw_next.illuminated b d
  rw [kept_sources] at c
  exact c

end NR15.Root.Hall
