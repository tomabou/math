import Rank2.Resize.Sound

/-! Polynomial composition for the same execution, including shapes
with no entries on one side. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Resize
open UniformMM Run Pencil Polynomial RightBasis
open UniformPre (Reduced)
variable {n p m b C : ℕ} {B : Config} {D E s : ℝ}

def packed (P Q : ℕ[X]) := P + Q.comp (1+32*(X*X)*P)

theorem packed_bound (hv : Valid B C D E s) {P Q : ℕ[X]}
    (a : Data n p m ℚ) (hm : m ≤ n*p)
    (hp : UniformPre.peak C n p m (inputLength a) ≤ P.eval (inputLength a))
    (f : Reduced m ℚ → Run (ℕ × Support m))
    (hf : ∀ x, (f x).peak ≤ Q.eval (inputLength x)) :
    (UniformPre.finish B bits a f).peak ≤ (packed P Q).eval (inputLength a) := by
  let r := UniformPre.run B bits a
  obtain ⟨_,_,hb,hx⟩ := hv.pre n p m ℚ rational _ a (input_small a)
  have hl : m ≤ inputLength a := by
    have hh := entries_card (base a)
    rw [Fintype.card_fin,Fintype.card_fin] at hh
    exact hm.trans (hh.trans (by unfold inputLength;omega))
  have hw : inputLength r.val.2 ≤ (1+32*(X*X)*P).eval (inputLength a) := by
    simp only [eval_add,eval_one,eval_mul,eval_ofNat,eval_X]
    refine (UniformPre.length_le hx).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hl hl)) hp) _
  rw [packed,eval_add,eval_comp]
  change max r.peak (max (f r.val.2).peak 0) ≤ _
  rw [Nat.max_zero]
  exact max_le ((hb.trans hp).trans (Nat.le_add_right ..))
    (((hf _).trans (Precision.eval_le _ hw)).trans (Nat.le_add_left ..))


theorem Valid.polynomial (hv : Valid B C D E s) (Q : ℕ[X]) :
    ∃ T : ℕ[X], ∀ n p m : ℕ, ∀ a : Data n p m ℚ, ∀ f : Kernel ℚ,
      (∀ x, (f (size n p m) x).peak ≤ Q.eval (inputLength x)) →
      (run B bits a f).peak ≤ T.eval (inputLength a) := by
  obtain ⟨P,hP⟩ := UniformPre.peak_polynomial C
  obtain ⟨R,hR⟩ := RightBasis.peak_polynomial C
  refine ⟨outer R (packed P Q),fun n p m a f hf => ?_⟩
  exact run_bits hv.square hv.pivots hv.two.le a
    (fun d y => UniformPre.finish B bits y (f d)) (hR n p m a)
    (fun x => packed_bound hv x (min_le_right ..) (hP n p _ x) (f _) hf)

end Rank2.Resize

