import FastLDMI.Crossing.Loss

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}


open Harvest
variable {m : Node k V → Node k V} {w : Unroll.Path P U s}

theorem telescope (f : Fin (k+1) → ℤ) :
    (∑ a : Fin k, (f a.castSucc - f a.succ)) = f 0 - f (Fin.last k) := by
  have v : (∑ a, f a) = ∑ a, f a := rfl
  conv_lhs at v => rw [Fin.sum_univ_succ]
  conv_rhs at v => rw [Fin.sum_univ_castSucc]
  rw [sum_sub_distrib]
  omega

variable {B : Matrix V V K}

namespace Pass
variable (r : Pass w Z m)
include r

theorem final_nn (v : Harvest.Closed w B) : 0 ≤ weight w m Z (Fin.last k) := by
  have z := r.joined_nn v (Fin.last k)
  have h : live m Z (Fin.last k) = joined m Z (Fin.last k) :=
    Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp r.end_empty) (joined_sub ..)
  rw [weight,h,sum_add_distrib]
  exact add_nonneg z (sum_nonneg fun _ _ => by decide)

theorem total (v : Harvest.Closed w B) : (∑ a, loss w m Z a) ≤
    (∑ i ∈ Z, (w.x 0).q i) + Z.card := by
  rw [loss_sum,sub_le_iff_le_add]
  have h : weight w m Z 0 = (∑ i ∈ Z, (w.x 0).q i) + Z.card := by
    simp [weight,initial,sum_add_distrib]
  have := r.final_nn v
  omega
where loss_sum : (∑ a, loss w m Z a) = weight w m Z 0 - weight w m Z (Fin.last k) :=
  telescope (weight w m Z)

theorem drift_nn (a : Fin k) : 0 ≤ drift w m Z a :=
  sum_nonneg fun _ h => sub_nonneg.mpr (r.no_gain h)

theorem parts (z : Stable P.mate Z) (v : Harvest.Closed w B) (a : Fin k) :
    (joined m Z a.castSucc).card + drift w m Z a + balance s (live m Z a.succ) a ≤
      loss w m Z a := by
  have u : balance s (live m Z a.succ) a ≤ balance s (live m Z a.succ) a * (s a).len :=
    le_mul_of_one_le_right (r.balance_nn z a) (positive (w:=w) a)
  have t := r.joined_nn v a.castSucc
  rw [r.event_eq]
  simp only [Fin.val_castSucc] at t
  omega

theorem loss_nonneg (z : Stable P.mate Z) (v : Harvest.Closed w B) (a : Fin k) :
    0 ≤ loss w m Z a := by
  have := r.parts z v a
  have := r.balance_nn z a
  have := r.drift_nn a
  omega

theorem free (z : Stable P.mate Z) (v : Harvest.Closed w B) (h : loss w m Z a = 0) :
    joined m Z a.castSucc = ∅ ∧ drift w m Z a = 0 ∧ balance s (live m Z a.succ) a = 0 := by
  have := r.parts z v a
  have := r.balance_nn z a
  have := r.drift_nn a
  rw [← card_eq_zero]
  omega

end Pass


end
end FastLDMI.Crossing
