import Rank2.RightBasis.Bridge

/-! Composition of rational bounds when the inner solver is any
algorithm with a certified bound on its execution. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.RightBasis
open Pencil Run UniformMM Polynomial
variable {n p m C : ℕ} {B : Config} {D s : ℝ}

def outer (P Q : ℕ[X]) := P + Q + (Polynomial.C 2 + Q.comp paddedCost)

theorem run_bits (hmm : UniformMM.Solves B C 1 1 1 s) (he : UniformElim.Solves B C D s)
    (hs : 2 ≤ s) (a : Data n p m ℚ) (q : Runner n p ℚ) {P Q : ℕ[X]}
    (hp : groupPeak C n p (inputLength a) ≤ P.eval (inputLength a))
    (hq : ∀ x, (q (size n p m) x).peak ≤ Q.eval (inputLength x)) :
    (run B bits a q).peak ≤ (outer P Q).eval (inputLength a) := by
  by_cases h : m ≤ n*p
  · rw [size,min_eq_left h] at hq
    simp only [run,ite_eq_left h,Run.bind_peak,step,Nat.zero_max,outer,eval_add]
    exact (hq a).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  rw [size,min_eq_right (le_of_not_ge h)] at hq
  obtain ⟨hu,hb,_⟩ := batches_ok hmm he hs (input_small a)
  have ht := finish_bits (q:=q (n*p)) hq a _ hu.size le_rfl
  rw [eval_add] at ht
  simp only [run,ite_eq_right h,Run.bind_peak,step,Nat.zero_max,outer,eval_add]
  exact max_le ((hb.trans hp).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
    (ht.trans (Nat.le_add_left ..))

theorem size_le (n p m : ℕ) : size n p m ≤ m := min_le_left ..

theorem size_length (a : Data n p m ℚ) : size n p m ≤ inputLength a := by
  have hh := entries_card (base a)
  rw [Fintype.card_fin,Fintype.card_fin] at hh
  exact (min_le_right ..).trans (hh.trans (by unfold inputLength;omega))

end Rank2.RightBasis

