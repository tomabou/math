import NR15.Root.HallCrossing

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

theorem Crossing.hub (m : i₀ ∈ original h d₀ S (X ∩ Q) Z) :
    h i₀ ∈ original h d₀ S (X ∩ Q) Z := by
  have r : i₀ ∈ Q := by
    rcases mem_union.mp m with p|p
    · exact (mem_inter.mp (mem_sdiff.mp p).1).2
    exact w.old (mem_inter.mp p).1 (mem_inter.mp p).2
  by_cases b : h i₀ ∈ X
  · exact w.keep (mem_inter.mpr ⟨b,w.closed _ r _ (w.before.idem _)⟩)
      (w.before.idem _).symm
  have y := (mem_union.mp m).resolve_left fun p =>
    b (fresh_arm w.before.idem w.choice (mem_inter.mp (mem_sdiff.mp p).1).1).1
  obtain ⟨p,v⟩ := mem_inter.mp y
  exact mem_union_right _ (mem_inter.mpr ⟨(w.still _ v b).2 ▸
    (fresh_arm w.after.idem w.extra.2.1 p).1,w.before.hub v⟩)

theorem Crossing.arm (m : i₀ ∈ original h d₀ S (X ∩ Q) Z) :
    ∃ l ∈ original h d₀ S (X ∩ Q) Z, l ≠ h l ∧ h l = h i₀ := by
  rcases mem_union.mp m with m|m
  · obtain ⟨_,j,p,u,v⟩ := fresh_arm w.before.idem (restrict_choice w.closed w.choice)
      (mem_sdiff.mp m).1

    by_cases a : j ∈ removed h d₀ (X ∩ Q) Z
    · obtain ⟨k,t,n,q,_⟩ := w.replaced a
      have z := w.out _ (w.post t) n
      exact ⟨_,mem_union_right _ (mem_inter.mpr ⟨t,z.1⟩),z.2,q.trans v⟩
    exact ⟨_,mem_union_left _ (mem_sdiff.mpr ⟨p,a⟩),u,v⟩
  obtain ⟨p,v⟩ := mem_inter.mp m
  by_cases n : i₀ = h i₀
  · have c : h i₀ ∉ X := fun t => disjoint_left.mp w.separate (n.symm ▸ t) (w.post p)
    obtain ⟨_,j,r,u,b⟩ := fresh_arm w.after.idem w.extra.2.1 p
    have z := w.out _ (w.post r) u
    have a := b.trans (w.still _ v c).2
    by_cases q : h j ∈ X
    · obtain ⟨k,t,g,_,_,y⟩ := w.key (w.post r) u q
      exact False.elim ((w.fork _ t g).2 ((a.symm.trans y) ▸ w.before.hub v))
    exact ⟨_,mem_union_right _ (mem_inter.mpr ⟨r,z.1⟩),z.2,
      (w.still _ z.1 q).2.symm.trans a⟩
  exact ⟨_,mem_union_right _ m,n,rfl⟩

end NR15.Root.Hall
