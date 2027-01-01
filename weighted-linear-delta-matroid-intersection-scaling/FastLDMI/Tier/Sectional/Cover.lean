import FastLDMI.Tier.Sectional.Groups

/-! # Costs and parities of unions of whole groups -/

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


variable [Fintype J] {D₀ : Finset I}

def groupAt (g : I → J) (j : J) : I → Prop := fun i => g i = j

def sliceOf (g : I → J) (j : J) (D : Finset I) := within (groupAt g j) D

def BalancedBy (g : I → J) (D : Finset I) := ∀ j, (sliceOf g j D).card % 2 = 0

theorem slice_mem (g : I → J) (j : J) (D : Finset I) (i : I) :
    i ∈ sliceOf g j D ↔ i ∈ D ∧ g i = j := mem_within ..

theorem decompose_sum {M : Type} [AddCommMonoid M] (g : I → J)
    (D : Finset I) (v : I → M) :
    ∑ j, ∑ i ∈ sliceOf g j D, v i = ∑ i ∈ D, v i := by
  have t (j : J) : sliceOf g j D = D.filter fun i => g i = j := by
    ext i; rw [slice_mem,mem_filter]
  simp only [t,sum_filter]
  rw [sum_comm]
  simp

theorem decompose_card (g : I → J) (D : Finset I) :
    ∑ j, (sliceOf g j D).card = D.card := by
  simpa using decompose_sum g D (fun _ => (1:ℕ))

theorem decompose_price (g : I → J) (D : Finset I) (q : I → ℤ) :
    ∑ j, cost q (sliceOf g j D) = cost q D := decompose_sum g D q

theorem slice_closed (h : Closed g C) (D : Finset I) (j : J) :
    sliceOf g j (within C D) = ∅ ∨ sliceOf g j (within C D) = sliceOf g j D := by
  by_cases t : ∃ i, g i = j ∧ C i
  · obtain ⟨i,rfl,a⟩ := t
    right
    ext k
    rw [slice_mem,slice_mem,mem_within]
    exact ⟨fun b => ⟨b.1.1,b.2⟩,fun b => ⟨⟨b.1,(h b.2).mpr a⟩,b.2⟩⟩
  left
  apply eq_empty_iff_forall_notMem.mpr
  intro i v
  obtain ⟨a,b⟩ := (slice_mem ..).mp v
  exact t ⟨i,b,(mem_within .. |>.mp a).2⟩

theorem BalancedBy.closed (a : BalancedBy g D₀) (p : Closed g C) :
    (within C D₀).card % 2 = 0 := by
  rw [←decompose_card g]
  apply Nat.mod_eq_zero_of_dvd
  apply Finset.dvd_sum
  intro j _
  apply Nat.dvd_of_mod_eq_zero
  rcases slice_closed p D₀ j with y|y
  · simp [y]
  rw [y]
  exact a _

theorem BalancedBy.coarser (a : BalancedBy g D₀) (p : Merges g f) :
    BalancedBy f D₀ := by
  intro j
  apply a.closed
  intro i l e
  unfold groupAt
  rw [p e]


end
end FastLDMI.Tier.Sectional
