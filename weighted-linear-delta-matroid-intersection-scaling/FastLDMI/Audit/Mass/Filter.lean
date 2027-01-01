import FastLDMI.Audit.Mass.Cache
import FastLDMI.Tier.Tiny.Tie
import FastLDMI.Polar.Weight

/-! # An invertible comparison at a lower repricing

Apply the determinant matching inequality after the monotone substitution
`z ↦ z - |z|`. This controls the negative part without requiring either a
bound on arc multiplicities or estimates on the sizes of matrix entries.
-/

open Finset LDMI Sum
namespace FastLDMI.Audit.Mass
open Polar Arbor Tier Tier.Panel Tier.Tail Tier.Install
noncomputable section
set_option maxHeartbeats 290000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3100

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
open Numeric

omit [DecidableEq T] [DecidableEq I] in
theorem ordinary_neg (q : Axes T I → ℤ) : -ordinary q ≤ mass q := by
  have n (r : I → ℤ) : -(∑ i, r i) ≤ (∑ i, |r i|) :=
    (neg_le_abs _).trans (abs_sum_le_sum_abs ..)
  have s := add_le_add (n (fun i => q (inr (inl i)))) (n (fun i => q (inr (inr i))))
  have t : 0 ≤ ∑ i : T, |q (inl i)| := sum_nonneg fun _ _ => abs_nonneg _
  unfold ordinary mass
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  omega

theorem filtered {V : Type} [Fintype V] [DecidableEq V]
    {q r : V → ℤ} {A : Matrix V V K} (u : IsUnit A.det) (z : Respects q r A⁻¹) :
    mass r - ∑ i, r i ≤ mass q - ∑ i, q i := by
  have c : Respects (fun i => q i - |q i|) (fun j => r j - |r j|) A⁻¹ := by
    intro i j v
    have d := z v
    dsimp only
    rcases le_total 0 (q i) with a|a
    · rw [abs_of_nonneg a,abs_of_nonneg (a.trans d)]; omega
    · rw [abs_of_nonpos a]
      rcases le_total 0 (r j) with b|b
      · rw [abs_of_nonneg b]; omega
      rw [abs_of_nonpos b]; omega
  have l := term_le c (Matrix.isUnit_nonsing_inv_det _ u).ne_zero
  simp only [sum_sub_distrib] at l
  unfold mass
  omega

theorem shift_mass {Q : Book (Axes T I) K} {x u : Store (Axes T I) K}
    {M L : Polar.Change (Axes T I) K} {A : Mat (Axes T I) K}
    {Y : Bin (Axes T I) K} {m : ℕ} {d B : ℤ}
    (v : Tier.Tiny.Transition m d Q Y x u L M A)
    (p : Q.mate = FastLDMI.mate) (h : ordinary u.q ≤ B) :
    mass u.q ≤ 2 * mass x.q + B := by
  have r := filtered v.unit v.above
  have a (i : T) : u.q (inl i) = x.q (inl i) := v.single _ (by rw [p];rfl)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,
      Fintype.sum_sum_type] at r
  simp only [a] at r
  have j := ordinary_neg x.q
  unfold ordinary at h j
  omega


end
end FastLDMI.Audit.Mass
