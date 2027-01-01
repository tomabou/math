import FastLDMI.Global.Logger.Digits

/-! # Strict order of the final prices for the original nonnegative values -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Logger
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  TS2.Recursive
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α f : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a : ℝ} {G : MM.Kernels}


open Numeric.Entry.StorageOps

variable {x y : EntryValue i K} {z : Result i K} {s : Bundle i K} {l : List (PairTable i K)}
    {A : First.M i K} {B : ChartMat i K} {b c : Fin i → ℤ} {γ : ℕ}


def integer (a : Fin i → ℕ) (j : Fin i) := (a j:ℤ)

theorem bound (w : Covered p v k) {a : Fin i → ℕ} (h : ∀ j, a j ≤ N) :
    ∀ j, (integer a j).natAbs ≤ sourceBound p.n N := by
  intro j
  rw [integer,Int.natAbs_natCast]
  exact (h j).trans ((Nat.le_mul_of_pos_left N w.pos).trans (Nat.le_add_left ..))

theorem reverse (w : Covered p v k) {a : Fin i → ℕ}
    (r : Final p A (Scaling.Driver.amplified p.n (integer a)) s B)
    (d e : Finset (Fin i)) (u : (∑ j ∈ d, a j) < (∑ j ∈ e, a j)) :
    (∑ j ∈ e, s.1.2.raw.label.chart.fee j) < (∑ j ∈ d, s.1.2.raw.label.chart.fee j) := by
  let x := s.1.2.raw.label
  let b := Scaling.Driver.amplified p.n (integer a)
  let z (j) := (x.marks j).z
  have t : x.chart.fee = fun j => -marked b z j := by
    have e : x.chart.Signed (marked b z) x.origin := r.digit.normal.valid.signs
    rw [Chart.Signed,r.reached.all] at e
    rw [e]
    ext j
    simp [change]
  change (∑ j ∈ e, x.chart.fee j) < (∑ j ∈ d, x.chart.fee j)
  rw [t,sum_neg_distrib,sum_neg_distrib,neg_lt_neg_iff]
  by_contra! bad
  have size : i ≤ p.n := by simpa using w.dim.pairs
  have q := unmark_le (c:=integer a) w.pos (choice_card e size) (choice_card d size)
    (z:=z) r.digit.marks bad
  unfold Scaling.total integer at q
  rw [← Nat.cast_sum,← Nat.cast_sum] at q
  omega

end
end FastLDMI.Global.Logger
