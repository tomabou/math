import FastLDMI.Tier.Track.Inherit

/-! # Total charge of one contraction

The continuing child pays for its own inherited axes by decreasing
potential. New axes and the hub are paid by growth in cell size. If
two children carry marks, the size increments of those two alone pay
for an unrestricted contraction.
-/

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

theorem patch {Z A : Finset V} (z : Z ⊆ A) (f g : V → ℕ)
    (a : ∀ j ∈ Z, f j ≤ g j) (d : ∀ j ∈ A, f j ≤ 5) :
    ∑ j ∈ A, f j ≤ ∑ j ∈ A, g j + 5 * (A.card-Z.card) := by
  have h := sum_le_sum (s:=A \ Z) (fun j p => d j (mem_sdiff.mp p).1)
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset z,Nat.mul_comm] at h
  have b := (sum_le_sum a).trans (sum_le_sum_of_subset z)
  rw [← sum_sdiff (f:=f) z,add_comm]
  exact Nat.add_le_add b h

namespace Segment
variable (b : Segment D w M m m' C h q p l)
include b

theorem limited (s : C.card < M) (a : i ∈ D ∩ C) :
    (∑ j ∈ C, (latent D w M m' p j + incidence q h l j)) ≤
      ∑ j ∈ C, latent D w M m q j + 10 * (∑ j ∈ D, gains M m m' j) := by
  by_cases y : D ∩ C ⊆ cell m i
  · let Z := (cell m i).erase h
    have f : Z ⊆ C := (erase_subset ..).trans (b.before (mem_inter.mp a).2)
    apply le_trans (patch f _ _ (fun j u =>
      b.inherited s a y (mem_erase.mp u).2 (mem_erase.mp u).1)
      (fun _ _ => Nat.add_le_add latent_le inc_le))
    have m₀ := b.one s a
    have m₁ := b.more (mem_inter.mp a).2
    have m₂ : (cell m i).card ≤ Z.card+1 := by
      by_cases t : h ∈ cell m i
      · unfold Z; rw [card_erase_of_mem t]; omega
      unfold Z; rw [erase_eq_of_notMem t]; omega
    omega
  apply le_trans (patch (empty_subset C) _ (latent D w M m q) (fun j u => (notMem_empty j u).elim)
    (fun _ _ => Nat.add_le_add latent_le inc_le))
  have z := b.two s a y
  rw [card_empty]
  omega

theorem bound :
    occur D M C q h l + ∑ j ∈ C, latent D w M m' p j ≤
      ∑ j ∈ C, latent D w M m q j + 10 * (∑ j ∈ D, gains M m m' j) := by
  unfold occur
  split
  · next g =>
    obtain ⟨i,a⟩ := g.2
    rw [Nat.add_comm,← sum_add_distrib]
    exact b.limited g.1 a
  next g =>
    have u : ∑ j ∈ C, latent D w M m' p j = 0 := sum_eq_zero fun j t => by
      rw [b.inside_term t,if_neg g]
    rw [u,add_zero]
    exact Nat.zero_le _

theorem mixed :
    occur D M C q h l + ∑ j, latent D w M m' p j ≤
      ∑ j, latent D w M m q j + 10 * (∑ j ∈ D, gains M m m' j) := by
  have eq : ∑ j ∈ Cᶜ, latent D w M m' p j = ∑ j ∈ Cᶜ, latent D w M m q j :=
    sum_congr rfl fun j u => b.outside_term (mem_compl.mp u)
  rw [← sum_add_sum_compl C,← sum_add_sum_compl C (latent D w M m q),eq]
  have k := b.bound
  omega

end Segment


end
end FastLDMI.Tier.Track
