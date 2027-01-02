import NR15.Root.HallHub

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

variable (w : Crossing K B h k₀ ρ d₀ S X T Q Z)
include w

theorem Crossing.disjoint (m : i₀ ∈ (X ∩ Q) \ removed h d₀ (X ∩ Q) Z)
    (n : i₀ ≠ h i₀) (p : j₀ ∈ Z ∩ S) (v : j₀ ≠ h j₀) (b : h i₀ = h j₀) :
    False := by
  obtain ⟨q,t⟩ := mem_inter.mp p
  obtain ⟨g,c⟩ := mem_sdiff.mp m
  have u := w.old_arm (w.post q) t v
  have a := w.upper_arm (w.post q) u (mem_inter.mp g).1 n b.symm
  exact c (mem_filter.mpr ⟨g,n,a.2 ▸ (fresh_arm w.after.idem w.extra.2.1 q).1⟩)

theorem Crossing.unique (m : i₀ ∈ original h d₀ S (X ∩ Q) Z) (n : i₀ ≠ h i₀)
    (p : j₀ ∈ original h d₀ S (X ∩ Q) Z) (v : j₀ ≠ h j₀) (b : h i₀ = h j₀) :
    i₀ = j₀ := by
  rcases mem_union.mp m with m|m <;> rcases mem_union.mp p with p|p
  · exact one_arm w.choice (mem_inter.mp (mem_sdiff.mp m).1).1 n
      (mem_inter.mp (mem_sdiff.mp p).1).1 v b
  · exact False.elim (w.disjoint m n p v b)
  · exact False.elim (w.disjoint p v m n b.symm)

  obtain ⟨t,a⟩ := mem_inter.mp m
  obtain ⟨q,d⟩ := mem_inter.mp p
  have u := w.old_arm (w.post t) a n
  have r := w.old_arm (w.post q) d v
  exact one_arm w.extra.2.1 t u q r ((w.class_of (w.post t) u (w.post q) r).mpr b)

theorem Crossing.choice_original : Path.Choice h id (original h d₀ S (X ∩ Q) Z) := by
  intro i m
  obtain ⟨j,v,b,n⟩ := w.arm m
  refine ⟨j,n,by change j ≠ h i; rw [← n]; exact b,?_⟩
  intro k p
  constructor
  · intro q
    by_cases a : k = h k
    · exact .inl (a.trans p)
    exact .inr (w.unique q a v b (p.trans n.symm))
  rintro (rfl|rfl)
  · exact w.hub m
  exact v

end NR15.Root.Hall
