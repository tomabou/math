import FastLDMI.Tier.Track.Cell

/-! # Costs in a cell containing one continuing marked child -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

variable {c x y d : ℤ} {M : ℕ} {C S₀ : Finset V} {m m' : V → V} {w : V → ℤ}

def Kept (D : Finset V) (w : V → ℤ) (m : V → V) (C : Finset V) (q : V → ℤ) (h : V) :=
  ∀ i ∈ D ∩ C, D ∩ C ⊆ cell m i →
    q h = q (m i) ∨ q h = cost w (D ∩ C) - q (m i)

structure Segment (D : Finset V) (w : V → ℤ) (M : ℕ)
    (m m' : V → V) (C : Finset V) (h : V) (q p : V → ℤ) (l : ℤ) : Prop
    extends Merge m m' C h where
  center : h ∈ C
  positive : 0 < l
  away : ∀ i, i ∉ C → q i = p i
  shift : C.card < M → ∀ i ∈ C, p i = grow q h l i
  inherit : C.card < M → Kept D w m C q h

namespace Segment
variable (b : Segment D w M m m' C h q p l)
include b

theorem outside_term (t : i ∉ C) : latent D w M m' p i = latent D w M m q i := by
  rw [latent,latent,b.outside_cell t,← b.outside _ t,← b.away _ t,
    ← b.away _ (b.outside_hub t)]

theorem inside_term (t : i ∈ C) :
    latent D w M m' p i =
    if C.card < M ∧ (D ∩ C).Nonempty then toll (cost w (D ∩ C)) (p h) (p i) else 0 := by
  rw [latent,b.after t,(b.scope i).mp t]

theorem same_fee (a : i ∈ D ∩ C) (t : D ∩ C ⊆ cell m i) :
    D ∩ cell m i = D ∩ C :=
  Subset.antisymm (inter_subset_inter (Subset.refl _) (b.before (mem_inter.mp a).2))
    (subset_inter inter_subset_left t)

theorem previous (s : C.card < M) (a : i ∈ D ∩ C) (t : D ∩ C ⊆ cell m i)
    (u : j ∈ cell m i) :
    latent D w M m q j = toll (cost w (D ∩ C)) (q h) (q j) := by
  have e := mem_cell.mp u
  rw [latent,← cell_eq e,b.same_fee a t,← e,
    if_pos ⟨(b.more (mem_inter.mp a).2).trans s,⟨_,a⟩⟩]
  rcases b.inherit s _ a t with r|r
  · rw [r]
  rw [r,toll_swap]

theorem inherited (s : C.card < M) (a : i ∈ D ∩ C) (t : D ∩ C ⊆ cell m i)
    (u : j ∈ cell m i) (d : j ≠ h) :
    latent D w M m' p j + incidence q h l j ≤ latent D w M m q j := by
  have g := b.before (mem_inter.mp a).2 u
  have r := b.center
  rw [b.inside_term g,b.previous s a t u,if_pos ⟨s,⟨_,a⟩⟩,b.shift s _ g,b.shift s _ r,
    grow,grow,if_pos rfl,if_neg d]
  exact toll_drop b.positive _ _ _

end Segment


end
end FastLDMI.Tier.Track
