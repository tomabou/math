import FastLDMI.Crossing.Parity
import FastLDMI.Canopy.Close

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

variable {B : Matrix V V K}

theorem fair (v : Harvest.Closed w B) (x : i ≠ j) (d : atTime w i j = n)
    (e : transformed w n.val i j ≠ 0) : -(w.x n.val).q i ≤ (w.x n.val).q j := by
  by_cases h : (w.x 0).m i = (w.x 0).m j
  · have u : P.mate i ≠ i := by
      intro g
      rcases ((Ground.small (w.valid 0) w.bottom).part i j).mp h.symm with r|r
      · exact x r.symm
      exact x (r.trans g).symm
    exact (v.saved d u).2 e
  have u := atTime_different w h d
  cases n using Fin.lastCases
  · simp only [Fin.val_last] at u e ⊢
    apply v.price
    rw [v.contact,Polar.exterior,of_apply,if_neg u]
    exact e
  next a =>
    obtain ⟨l,r⟩ := inside w d h
    obtain ⟨f,g⟩ := low_read (w.step a) ((w.valid a).unit v.alt) l r u
    exact g (fun t => e (f.symm.trans t))

theorem pair_nn {x : V → V} {q : V → ℤ} (z : Paired x Z) (b : ∀ i ∈ Z, -q i ≤ q (x i)) :
    0 ≤ ∑ i ∈ Z, q i := by
  have u : ∑ i ∈ Z, q (x i) = ∑ i ∈ Z, q i :=
    sum_bij' (fun i _ => x i) (fun i _ => x i) (fun _ h => z.mem h) (fun _ h => z.mem h)
      (fun _ h => z.inv h) (fun _ h => z.inv h) (fun _ _ => rfl)
  have t := sum_le_sum b
  rw [sum_neg_distrib,u] at t
  omega

namespace Pass
variable (r : Pass w Z m)
include r

theorem joined_nn (v : Harvest.Closed w B) (n : Fin (k+1)) :
    0 ≤ ∑ i ∈ joined m Z n, (w.x n.val).q i := by
  refine pair_nn (r.pairs n) ?_
  intro i h
  exact fair v ((r.pairs n).ne h).symm (r.contact h).1 (r.contact h).2

theorem no_gain (h : i ∈ depart m Z a.castSucc) :
    (w.x a).q (target m a.castSucc i) ≤ (w.x a).q i := by
  rcases change_ne (r.move h).2 with g|⟨g,u⟩
  · rw [g]
  rw [g]
  exact (w.step a).minimal u

end Pass


end
end FastLDMI.Crossing
