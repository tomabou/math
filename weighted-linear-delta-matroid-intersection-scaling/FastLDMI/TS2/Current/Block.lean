import FastLDMI.TS2.Current.Seed

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Current

open Pulse (ref read fmul fsub tab tab_val tab_le bind_val bind_time ref_val ref_time
  test test_val test_time equal)
open Unroll
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {v : Axis V} {P : Input V K} {r f : V → K} {k : ℕ}
    {x y : Stripe V K} {D : Finset V} {s : Fin k → Event V K}
    {o : Event V K} {L M : Matrix V V K} {h : V}

open Recursive
variable {m : ℕ} {Q G B : PairTable m K} {p : Labels m} {α : Labels m → K}
    {u : Axis (Space m)} {S : Chart (Nodes m) (Fin m) K}
    {W : Finset (Space m)} {t : Fin k → Event (Space m) K}

theorem intact (w : Unroll.Path (plant S) W t) (a : Alt S.mat) :
    Localized ((w.L 0).submatrix (inr : Labels m → Space m) inr) := by
  have o : IsUnit (w.L 0).det := (w.valid 0).unit a
  refine ⟨(Harvest.intact w univ).unit inner o,?_⟩
  intro j x y n
  have p := Harvest.intact w {j} (show w.L 0 (inr x) (inr y) ≠ 0 from n)
  rcases x with i|i <;> rcases y with b|b <;> simpa [index] using p

theorem readout (w : Unroll.Path (plant S) W t) (a : Alt S.mat) (α : Labels m → K) :
    source (Gauge.pull ((w.L 0).submatrix inr inr) α) = Gauge.pull (w.L 0) (source α) := by
  rw [Gauge.pull,(Harvest.intact w univ).sub_inv inner ((w.valid 0).unit a)]
  ext p
  rcases p with j|p
  · have e (p : Labels m) : (w.L 0)⁻¹ (inr p) (inl j) = 0 := by
      by_contra n
      have r := (Harvest.intact w univ).inv n
      cases p <;> simp at r
    simp [Gauge.pull,source,vecMul,dotProduct,Fintype.sum_sum_type,e]
  simp [Gauge.pull,source,vecMul,dotProduct,Fintype.sum_sum_type]

end Current

end
end FastLDMI.TS2
