import FastLDMI.Global.Finder.Audit

/-! # The unmarked opening invoice against the existing top-rank potential -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Finder
open Polar Arbor
noncomputable section

namespace Path
open Stability FastLDMI.Motion Isle
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P Q : Arbor.Input V K} {h i j k : V} {L M N : Matrix V V K}
    {C D E : Finset V} {q : V → ℤ} {f : V → K} {x y z : Store V K}
    {d : FastLDMI.Motion.Decision V K} {a : V → Twig V K} {b : Bed V K} {u l p : ℤ}
    {τ : Twig V K} {n r A : ℕ}

open Meter

def openings (D C : Finset V) (x y : Store V K) :=
  ∑ i ∈ C, missing (quiet D (path C x i)) (path C y i)

theorem charge_height (z : Meter.Shift C (top n C x) (top n C y) 0) (A r : ℕ) :
    (A:ℤ) * (∑ i ∈ C, (above n C x i - above n C y i)) ≤
      value n A r C x - value n A r C y := by
  have w : credit A r C (top n C x) (top n C y) 0 = _ :=
    credit_eq A r C (top n C x) (top n C y) 0
  rw [credit,mul_zero,add_zero] at w
  rw [value,value,w,Finset.mul_sum]
  refine sum_le_sum fun i p => ?_
  have q := Meter.dropAt_base (B:=r) le_rfl z p
  rw [Meter.top_height _ _ p,Meter.top_height _ _ p,add_zero] at q
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left q (by positivity))
    (Meter.loss_nonneg z p)

theorem collected (z : Meter.Shift C (top n C x) (top n C y) 0)
    (q : ∑ i ∈ C, expend n D C x y i ≤ 4*(n:ℤ)*(C ∩ D).card) (r : ℕ) :
    (n:ℤ)^2 * openings D C x y ≤ 4*(n:ℤ)^3*D.card +
      (value n (n^2) r C x - value n (n^2) r C y) := by
  have w := charge_height z (n^2) r
  rw [sum_sub_distrib] at w
  have h : (openings D C x y:ℤ) + (∑ i ∈ C, above n C y i) -
      (∑ i ∈ C, above n C x i) ≤ 4*(n:ℤ)*D.card := by
    rw [openings,Nat.cast_sum,← sum_add_distrib,← sum_sub_distrib]
    exact q.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast card_le_card (inter_subset_right (s₁:=C) (s₂:=D))) (by positivity))
  push_cast at w
  linarith only [w,mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℤ))]

end Path

end
end FastLDMI.Global.Finder
