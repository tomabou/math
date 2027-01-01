import FastLDMI.Tier.Sectional.Patch

/-! # Block-diagonal maps and changes of partition -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Sectional
open Polar Bundle Arbor
noncomputable section
variable {I J L K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq L] [Field K]
  {C P : I → Prop} {D : J → Prop} {E : L → Prop}
  {A : Matrix I J K} {B : Matrix J L K} {X Y : Matrix I I K}
  {i j : I}

variable [Fintype I] {F G : Polar.Change I K} {R : Rep I K}
  {U W : Finset I} {x : H I → K}

variable {q r q' r' p s : I → ℤ} {l : ℤ}

variable {g f : I → J}


def Aligned (g : I → J) (X : Matrix I I K) : Prop :=
  ∀ ⦃i j⦄, X i j ≠ 0 → g i = g j

def Closed (g : I → J) (C : I → Prop) : Prop :=
  ∀ ⦃i j⦄, g i = g j → (C i ↔ C j)

def Merges (g f : I → J) : Prop :=
  ∀ ⦃i j⦄, g i = g j → f i = f j

def Grouped (g : I → J) (F : Polar.Change I K) := Aligned (g ∘ slot) F

theorem Aligned.split (h : Aligned g X) (v : Closed g C) : Split C C X :=
  fun _ _ n => v (h n)

theorem Closed.level (g : I → J) (i : I) : Closed g (fun j => g j = g i) :=
  fun _ _ e => by dsimp only; rw [e]

theorem Aligned.iff : Aligned g X ↔ ∀ C, Closed g C → Split C C X := by
  refine ⟨fun h _ => h.split,fun v i j n => ?_⟩
  exact (v _ (Closed.level g j) n).mpr rfl

theorem Aligned.coarser (h : Aligned g X) (v : Merges g f) : Aligned f X :=
  fun _ _ n => v (h n)

theorem Aligned.transpose (h : Aligned g X) : Aligned g Xᵀ :=
  fun _ _ n => (h n).symm

theorem Aligned.inverse (h : Aligned g X) : Aligned g X⁻¹ :=
  Aligned.iff.mpr fun _ u => (h.split u).inverse

theorem Aligned.mul (h : Aligned g X) (v : Aligned g Y) : Aligned g (X*Y) :=
  Aligned.iff.mpr fun _ u => (h.split u).mul (v.split u)

theorem Aligned.one (g : I → J) : Aligned g (1:Matrix I I K) :=
  Aligned.iff.mpr fun _ _ => one_split _

theorem Aligned.confined (v : Trial.Confined C X) (h : ∀ i j, C i → C j → g i = g j) :
    Aligned g X := by
  intro i j n
  by_cases t : i = j
  · rw [t]
  have b := v i j (by simpa [one_apply,t] using n)
  exact h _ _ b.1 b.2

theorem lift_eq (C : I → Prop) (i : H I) : lift C i = C (slot i) := by
  cases i <;> rfl

theorem Grouped.split (h : Grouped g F) (v : Closed g C) :
    Split (lift C) (lift C) F := by
  intro i j n
  rw [lift_eq,lift_eq]
  exact v (h n)

theorem Grouped.iff : Grouped g F ↔ ∀ C, Closed g C → Split (lift C) (lift C) F := by
  refine ⟨fun h _ => h.split,fun v i j n => ?_⟩
  have b := v _ (Closed.level g (slot j)) n
  rw [lift_eq,lift_eq] at b
  exact b.mpr rfl

theorem Grouped.coarser (h : Grouped g F) (v : Merges g f) : Grouped f F :=
  fun _ _ n => v (h n)

theorem Grouped.inverse (h : Grouped g F) : Grouped g F⁻¹ := Aligned.inverse h

theorem Grouped.mul (h : Grouped g F) (v : Grouped g G) : Grouped g (F*G) := Aligned.mul h v

theorem Grouped.one (g : I → J) : Grouped g (1:Polar.Change I K) := Aligned.one _

theorem Grouped.confined (v : Trial.Confined (lift C) F)
    (h : ∀ i j, C i → C j → g i = g j) : Grouped g F := by
  apply Aligned.confined v
  intro i j a b
  rw [lift_eq] at a b
  exact h _ _ a b

theorem Grouped.turn (g : I → J) (U : Finset I) : Grouped g (Polar.turn K U) :=
  Grouped.iff.mpr fun _ _ => split_turn _ _

theorem Aligned.basis (h : Aligned g X) : Grouped g (Polar.basis X) :=
  Grouped.iff.mpr fun _ u => split_basis (h.split u)

theorem Aligned.slide (h : Aligned g X) : Grouped g (Polar.slide X) :=
  Grouped.iff.mpr fun _ u => split_slide (h.split u)


end
end FastLDMI.Tier.Sectional
