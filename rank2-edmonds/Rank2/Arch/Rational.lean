import Rank2.Arch.Rating
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-! The ordinary numerator and denominator length is an instance of the
abstract height bound, with common scales supplied by field elements. -/
set_option autoImplicit false
noncomputable section
namespace Rank2

theorem bits_of_scaled {x : ℚ} {d b : ℕ} {z : ℤ}
    (hd : 0 < d) (heb : d ≤ 2^b)
    (hz : z.natAbs ≤ 2^b) (he : x * (d : ℚ) = (z : ℚ)) :
    bits x ≤ b+2 := by
  have h : x = Rat.divInt z (d : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast]
    exact (eq_div_iff (by positivity)).mpr he
  have he' : 2^b < 2^(b+1) := by
    rw [pow_succ]
    have : 0 < 2^b := by positivity
    omega
  unfold bits
  rw [h, Nat.add_comm 1]
  refine Nat.add_le_add_right (max_le (Nat.size_le.mpr ?_) (Nat.size_le.mpr ?_)) _
  · rw [Rat.num_divInt]
    refine lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) ?_
    rw [Int.sign_natCast_of_ne_zero hd.ne', one_mul]
    exact lt_of_le_of_lt hz he'
  · rw [Rat.den_divInt, ite_eq_right (by omega : (d : ℤ) ≠ 0), Int.natAbs_natCast]
    exact lt_of_le_of_lt ((Nat.div_le_self _ _).trans heb) he'

theorem bits_fraction {x : ℚ} {z d : ℤ} {b : ℕ}
    (hd : d ≠ 0) (hd' : d.natAbs ≤ 2^b) (hz : z.natAbs ≤ 2^b)
    (he : x * (d : ℚ) = (z : ℚ)) : bits x ≤ b+2 := by
  have hh := Int.natAbs_pos.mpr hd
  rcases Int.natAbs_eq d with h|h
  · apply bits_of_scaled hh hd' hz
    rw [h,Int.cast_natCast] at he
    exact he
  · apply bits_of_scaled hh hd' (z := -z) (by simpa using hz)
    have ho : (d.natAbs:ℤ) = -d := by omega
    rw [← Int.cast_natCast,ho,Int.cast_neg,Int.cast_neg,mul_neg,he]

def integralLength (b : ℕ) (x : ℚ) := ∃ z : ℤ, z.natAbs ≤ 2^b ∧ x = (z : ℚ)

def ratingQ : Rating ℚ where
  char := inferInstance
  cost := bits
  valid := integralLength
  mono := by
    rintro x b c ⟨z,hz,rfl⟩ hc
    exact ⟨z,hz.trans (Nat.pow_le_pow_right (by decide) hc),rfl⟩
  zero := ⟨0,by decide,by simp⟩
  one := ⟨1,by decide,by simp⟩
  neg := by
    rintro x b ⟨u,hu,rfl⟩
    exact ⟨-u,by simpa using hu,by simp⟩
  mul := by
    rintro x y b c ⟨z,hz,rfl⟩ ⟨u,hu,rfl⟩
    exact ⟨z*u,by rw [Int.natAbs_mul,pow_add]; exact Nat.mul_le_mul hz hu,by simp⟩
  add := by
    rintro x y b ⟨z,hz,rfl⟩ ⟨u,hu,rfl⟩
    refine ⟨z+u,(Int.natAbs_add_le _ _).trans ?_,by simp⟩
    rw [pow_succ,mul_two]
    exact Nat.add_le_add hz hu
  sum := by
    intro I s u b c hu hc
    choose z hz he using hu
    refine ⟨∑ i ∈ s, z i, (Int.natAbs_sum_le s z).trans ?_, ?_⟩
    · have h := Finset.sum_le_card_nsmul s (fun i => (z i).natAbs) (2^b) (fun i _ => hz i)
      rw [nsmul_eq_mul] at h
      rw [pow_add, Nat.mul_comm]
      exact h.trans (Nat.mul_le_mul_right _ hc)
    · rw [Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ => he i
  repr := by
    intro x
    have hnum := Nat.size_le.mp (show x.num.natAbs.size ≤ bits x by unfold bits; omega)
    have hden := Nat.size_le.mp (show x.den.size ≤ bits x by unfold bits; omega)
    have h := x.den_pos
    exact ⟨(x.den:ℚ),by positivity,⟨(x.den:ℤ),by simpa using hden.le, by simp⟩,
      ⟨x.num,hnum.le,Rat.mul_den_eq_num _⟩⟩
  price := by
    rintro x d b hd ⟨q,hq,rfl⟩ ⟨z,hz,he⟩
    exact bits_fraction (by exact_mod_cast hd) hq hz he

def rational : Gauge ℚ := some ratingQ
@[simp] theorem height_rational : height rational = bits := rfl

end Rank2
