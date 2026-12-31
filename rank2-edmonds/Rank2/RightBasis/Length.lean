import Rank2.RightBasis.Decode
import Rank2.Prime.ExponentPeak
import Rank2.Precision.Length

/-! Bit bounds for padded input. Neither dimension needs to be
bounded by the scalar input length when the other dimension is zero. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.RightBasis
open Pencil Polynomial
variable {n p m d b : ℕ} {K : Type} [Field K] {a : Data n p m K} {g : Gauge K}

theorem pad_bound (ha : InputBound g b a) (u : Book m) (d : ℕ) :
    InputBound g (b+2) (pad a u d) := by
  refine ⟨ha.1.mono (Nat.le_add_right ..),?_,?_⟩
  · intro i j
    change height g (padPart u a.2.1 j.1 i j.2) ≤ _
    unfold padPart
    split
    · exact (ha.2.1 i (_,j.2)).trans (Nat.le_add_right ..)
    · exact (height_zero g).trans (Nat.le_add_left ..)
  · intro j i
    change height g (padPart u a.2.2 j.1 j.2 i) ≤ _
    unfold padPart
    split
    · exact (ha.2.2 (_,j.2) i).trans (Nat.le_add_right ..)
    · exact (height_zero g).trans (Nat.le_add_left ..)

def paddedCost : ℕ[X] := C 1 + (X + C 4 * X * X)*(X + C 2)

theorem length_bound (a : Data n p m ℚ) (u : Book m) (hd : d ≤ n*p) :
    inputLength (pad a u d) ≤ paddedCost.eval (inputLength a) := by
  obtain ⟨hc,hu,hv⟩ := pad_bound (input_small a) u d
  have H := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
    (Exponent.entries_upper hc) 1) (Exponent.entries_upper hu)) (Exponent.entries_upper hv)
  have h := entries_card (base a)
  simp only [Fintype.card_fin,line_size] at H h
  let L := inputLength a
  have hL : n*p ≤ L := by unfold L inputLength;omega
  have h₁ : n*d ≤ L*L := by
    by_cases hp : 0 < p
    · exact Nat.mul_le_mul ((Nat.le_mul_of_pos_right _ hp).trans hL) (hd.trans hL)
    have hz : d = 0 := by simpa [Nat.eq_zero_of_not_pos hp] using hd
    simp [hz]
  have h₂ : d*p ≤ L*L := by
    by_cases hn : 0 < n
    · exact Nat.mul_le_mul (hd.trans hL) ((Nat.le_mul_of_pos_left _ hn).trans hL)
    have hz : d = 0 := by simpa [Nat.eq_zero_of_not_pos hn] using hd
    simp [hz]
  simp only [paddedCost,eval_add,eval_C,eval_X,eval_mul]
  refine H.trans ?_
  calc
    _ = 1+(n*p+2*(n*d)+2*(d*p))*(L+2) := by unfold L;ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (show
      n*p+2*(n*d)+2*(d*p) ≤ L+4*L*L by rw [Nat.mul_assoc];omega)) _

theorem finish_bits {q : Data n p d ℚ → Run (ℕ × Support d)} {P : ℕ[X]}
    (hp : ∀ x : Data n p d ℚ, (q x).peak ≤ P.eval (inputLength x))
    (a : Data n p m ℚ) (u : Book m) (hu : u.count ≤ d) (hd : d ≤ n*p) :
    (finish q bits a u).peak ≤ (C 2 + P.comp paddedCost).eval (inputLength a) := by
  rw [eval_add,eval_C,eval_comp]
  exact (finish_peak q rational a u hu).trans (Nat.add_le_add_left
    ((hp _).trans (Precision.eval_le _ (length_bound a u hd))) _)

end Rank2.RightBasis
