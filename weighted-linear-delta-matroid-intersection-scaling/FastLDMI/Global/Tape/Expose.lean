import FastLDMI.Global.Tape.Form

/-! # An exposed family of physical axes amid arbitrary shadow columns -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Tape
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Delivery Pulse
noncomputable section

variable {V U W K A B : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [DecidableEq K]
    {v : Axis V} {e : Axis U} {w : Axis W} {s t : Stage U K}
    {l r z : Pack U K} {S : Finset ℕ} {M m a c d β γ R n i : ℕ}
    {T : MM.Seed} {H : List Tag}
variable {J : Finset V} {X : Matrix U V K} {ι : V → U}
    {i₀ : V} {j : U} {F G : Matrix V V K}

structure Bare (J : Finset V) (ι : V → U) (X : Matrix U V K) : Prop where
  inj : Function.Injective ι
  row : ∀ i ∈ J, ∀ j, X (ι i) j = if i = j then 1 else 0
  col : ∀ i ∈ J, ∀ j, X j i = if ι i = j then 1 else 0

namespace Bare
variable (h : Bare J ι X)
include h

theorem at_physical (c : i₀ ∈ J) (y : V → K) :
    (X *ᵥ y) (ι i₀) = y i₀ := by
  simp [mulVec,dotProduct,h.row i₀ c]

theorem physical_at (c : i₀ ∈ J) (x : U → K) :
    (Xᵀ *ᵥ x) i₀ = x (ι i₀) := by
  simp [mulVec,dotProduct,h.col i₀ c]

theorem lower (x : U → K) (y : V → K) :
    Xᵀ *ᵥ swapOn (J.image ι) x (X *ᵥ y) = swapOn J (Xᵀ *ᵥ x) y := by
  ext i
  by_cases c : i ∈ J
  · rw [h.physical_at c]
    simp only [swapOn,if_pos c,if_pos (mem_image_of_mem ι c),h.at_physical c]
  rw [swapOn,if_neg c]
  apply Finset.sum_congr rfl
  intro j _
  by_cases t : j ∈ J.image ι
  · obtain ⟨k,w,rfl⟩ := mem_image.mp t
    dsimp only
    rw [transpose_apply,h.row k w,if_neg (fun q : k = i => c (q ▸ w))]
    exact (zero_mul _).trans (zero_mul _).symm
  rw [swapOn,if_neg t]

theorem upper (x : U → K) (y : V → K) :
    X *ᵥ swapOn J y (Xᵀ *ᵥ x) = swapOn (J.image ι) (X *ᵥ y) x := by
  ext j
  by_cases c : j ∈ J.image ι
  · conv_rhs => rw [swapOn,if_pos c]
    obtain ⟨i,p,rfl⟩ := mem_image.mp c
    rw [h.at_physical p,swapOn,if_pos p,h.physical_at p]
  conv_rhs => rw [swapOn,if_neg c]
  apply Finset.sum_congr rfl
  intro i _
  by_cases w : i ∈ J
  · dsimp only
    rw [h.col i w,if_neg (fun q => c (mem_image.mpr ⟨i,w,q⟩))]
    exact (zero_mul _).trans (zero_mul _).symm
  rw [swapOn,if_neg w]

end Bare

end
end FastLDMI.Global.Tape
