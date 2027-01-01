import FastLDMI.Audit.Mass.Fold
import FastLDMI.Audit.Mass.Prices
import FastLDMI.Tier.Rewrite.Record

/-! # The sum of ordinary prices is bounded by the active fees.

Only an upper bound is needed. A large negative ordinary price is accounted
for by the previous forest through an invertible, price-filtered matrix.
-/

open Finset LDMI Sum
namespace FastLDMI.Audit.Mass
open Polar Arbor Tier Tier.Panel Tier.Tail Tier.Install
noncomputable section
set_option maxHeartbeats 290000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3100

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
open Numeric Scaling

def ordinary (q : Axes T I → ℤ) :=
  (∑ i : I, q (inr (inl i))) + ∑ i : I, q (inr (inr i))

omit [DecidableEq T] [DecidableEq I] [Fintype T] in
theorem total_fee {w : I → ℤ} {F : ℤ} (h : ∀ i, |w i| ≤ F) (s : Finset I) :
    |total w s| ≤ Fintype.card I * F := by
  unfold total
  apply (abs_sum_le_sum_abs ..).trans
  have a : (∑ i ∈ s, |w i|) ≤ ∑ i, |w i| :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
  apply a.trans
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _ => h i)

theorem charges {A : Mat (Axes T I) K} {α : I → ℤ} {y : Face T I K}
    {f : Snapshot T I K} {F : ℤ} (a : Actual A α y f)
    (h : ∀ i, |weight α y.marks i| ≤ F) :
    ordinary f.tree.q ≤ 10 * (Fintype.card I : ℤ) * F := by
  obtain ⟨P,M,c,t⟩ := a.forest
  have s : (∑ i, excess P f.tree.q i) ≤ 0 := all t (Span.all _)
  have e : Tier.Rewrite.Witness P f.saved y.chart.live y.chart.price
      (weight α y.marks) := c.input
  simp only [excess,sum_sub_distrib,sum_add_distrib,←mul_sum,c.correct,e.mate,e.pay] at s
  simp [Fintype.sum_sum_type,FastLDMI.mate] at s
  have b := (abs_le.mp (total_fee h y.origin)).1
  have d := (abs_le.mp (total_fee h f.saved.saved)).2
  have v := a.projects.value
  have k : (∑ i, change f.saved.saved (weight α y.marks) i) ≤
      Fintype.card I * F := by
    refine (le_abs_self _).trans ?_
    have z : ∀ i, |change f.saved.saved (weight α y.marks) i| ≤ F := by
      intro i
      rw [change]
      split <;> simpa using h i
    exact total_fee z univ
  unfold ordinary
  rw [mul_assoc]
  omega


end
end FastLDMI.Audit.Mass
