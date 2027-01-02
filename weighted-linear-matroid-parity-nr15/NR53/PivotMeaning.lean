import NR53.PivotLayout

/-! A principal submatrix on exactly the exchanged pair labels and deleted singleton labels recognizes precisely a completed basis. This equivalence is independent of the numerical dictionary state. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}

open Ordinary
variable {N : Family F (Fin n) (Name p S)} {B : Hubs N H}
  {e : LocalAxes J S ≃ Fin r} {place : End p S → Fin n}

structure BaseForm (A : Mat F r p) (J : Selection p) (S : Selection r)
    (a : Layout p S n) (C : Matrix (Fin n) (Fin n) F) : Prop where
  basis : Completed A J S
  alt : Alt C
  test : ∀ V T, T ⊆ S → (NonsingularOn C (a.domain V T) ↔ Completed A (J ∆ V) T)

variable (q : Physical A e B place f)
include q

theorem tagged_axes (V : Selection p) (T : Selection r) :
    Set.range (injectPorts B (taken B T) (V.image (realId p S))) =
      (layout (original q w L)).domain V T := by
  let a := layout (original q w L)
  have u (i) : a.unit i = B.tip (.inr i) := (q.tip_slot _).symm
  ext x
  change _ ↔ x ∈ a.order V ++ a.cuts T
  rw [List.mem_append,a.real,a.single]
  constructor
  · rintro ⟨i|⟨⟨k,h⟩,b⟩,rfl⟩
    · right
      obtain ⟨j,l,t⟩ := taken_iff.mp i.property
      exact ⟨j,l,(u j).trans t⟩
    · obtain ⟨j,p,rfl⟩ := mem_image.mp h
      exact Or.inl ⟨j,p,b,q.lab _ _⟩
  · rintro (⟨i,h,b,rfl⟩|⟨j,l,rfl⟩)
    · exact ⟨.inr (⟨_,mem_image_of_mem (realId p S) h⟩,b),q.lab _ _⟩
    · exact ⟨.inl ⟨_,taken_iff.mpr ⟨j,l,(u _).symm⟩⟩,rfl⟩

theorem recorded_basis (h : Completed A J S) :
    BaseForm A J S (layout (original q w L)) N.B := by
  refine ⟨h,N.form,fun V T t => ?_⟩
  have d := by_change J V S
  rw [← q.combined_test h d t,invertible,and_iff_right (q.union_inj (q.only_real d) T),
    tagged_axes (w:=w) (L:=L) q]

omit q in
theorem BaseForm.congr {a : Layout p S n} {Y : Mat F r p}
    (q : BaseForm A J S a C) (b : ∀ J S, Completed A J S ↔ Completed Y J S) :
    BaseForm Y J S a C :=
  ⟨(b _ _).mp q.basis,q.alt,fun V T t => (q.test V T t).trans (b _ _)⟩

end NR53.Branched
