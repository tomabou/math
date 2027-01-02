import NR15.Root.HallUnique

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

theorem expand_by (A : Finset I) (d : I → I) (p : ∀ i ∈ A, Socket K (d i) i)
    (m : ∀ i ∈ A, Disjoint ({d i,i} : Finset I) T)
    (q : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint ({d i,i} : Finset I) {d j,j}) :
    Expand K (A.image d) T ((A.biUnion fun i => {d i,i}) ∪ T) := by
  suffices ∀ S ⊆ A, Expand K (A.image d) T ((S.biUnion fun i => {d i,i}) ∪ T) from
    this A (Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simpa using (Expand.refl : Expand K (A.image d) T T)
  | @insert i S n ih =>
    intro v
    have g := v (mem_insert_self ..)
    have b := (subset_insert ..).trans v
    rw [biUnion_insert,union_assoc]
    refine .more (ih b) (p _ g) (mem_image_of_mem _ g) (disjoint_union_right.mpr ⟨?_,m _ g⟩)
    rw [disjoint_biUnion_right]
    exact fun j t => q _ g _ (b t) (fun y => n (y.symm ▸ t))

variable (w : Crossing K B h k₀ ρ d₀ S X T Q Z)
include w

theorem Crossing.original_sub : original h d₀ S (X ∩ Q) Z ⊆ Q := by
  intro i p
  rcases mem_union.mp p with m|m
  · exact (mem_inter.mp (mem_sdiff.mp m).1).2
  exact w.old (mem_inter.mp m).1 (mem_inter.mp m).2

theorem Crossing.signal :
    Live h Q (original h d₀ S (X ∩ Q) Z) ∧ original h d₀ S (X ∩ Q) Z ≠ X ∩ Q := by
  obtain ⟨i,g⟩ := w.extra.2.2
  obtain ⟨_,j,q,p,_⟩ := fresh_arm w.after.idem w.extra.2.1 g
  have m : j ∈ original h d₀ S (X ∩ Q) Z :=
    mem_union_right _ (mem_inter.mpr ⟨q,(w.out _ (w.post q) p).1⟩)
  exact ⟨⟨w.original_sub,w.choice_original,⟨_,m⟩⟩,fun y =>
    disjoint_left.mp w.separate (mem_inter.mp (y ▸ m)).1 (w.post q)⟩

end NR15.Root.Hall
