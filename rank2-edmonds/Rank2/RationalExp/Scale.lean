import Rank2.Synth.Weight
import Rank2.Height

/-! Integer witnesses after clearing a common denominator. The
parameter that charges a sum also pays for one more denominator.
The witnesses are not inspected by the program. -/
set_option autoImplicit false
namespace Rank2.Synth

variable {D H b c n p m : ℕ} {x : ℕ → ℚ} {y z : ℚ}

namespace RationalExp

def Short (b : ℕ) (y : ℚ) := ∃ v : ℤ, v.natAbs ≤ 2^b ∧ y = (v : ℚ)

theorem Short.nat (hD : D ≤ 2^H) : Short H (D : ℚ) :=
  ⟨D,by simpa using hD,by simp⟩

theorem Short.mono (hy : Short b y) (h : b ≤ c) : Short c y := by
  obtain ⟨v,hv,e⟩ := hy
  exact ⟨v,hv.trans (Nat.pow_le_pow_right (by decide) h),e⟩

theorem Short.neg (hy : Short b y) : Short b (-y) := by
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨-v,by simpa using hv,by simp⟩

theorem Short.add (hy : Short b y) (hz : Short b z) : Short (b+1) (y+z) := by
  obtain ⟨u,hu,rfl⟩ := hy
  obtain ⟨v,hv,rfl⟩ := hz
  refine ⟨u+v,(Int.natAbs_add_le _ _).trans ?_,by simp⟩
  rw [pow_succ,mul_two]
  exact Nat.add_le_add hu hv

theorem Short.mul (hy : Short b y) (hz : Short c z) : Short (b+c) (y*z) := by
  obtain ⟨u,hu,rfl⟩ := hy
  obtain ⟨v,hv,rfl⟩ := hz
  refine ⟨u*v,?_,by simp⟩
  rw [Int.natAbs_mul,pow_add]
  exact Nat.mul_le_mul hu hv

structure Common (x : ℕ → ℚ) (D H : ℕ) : Prop where
  pos : 0 < D
  bound : D ≤ 2^H
  scaled : ∀ i, Short H (x i * (D : ℚ))

def Bound (D H b : ℕ) (y : ℚ) := Short ((H+1)*b) (y*(D:ℚ)^b)

theorem Bound.mono (hy : Bound D H b y) (hD : D ≤ 2^H) (h : b ≤ c) :
    Bound D H c y := by
  induction h with
  | refl => exact hy
  | step h ih =>
    rw [Bound,pow_succ,← mul_assoc,Nat.mul_succ]
    exact Short.mul ih ((Short.nat hD).mono (Nat.le_succ _))

theorem Bound.neg (hy : Bound D H b y) : Bound D H b (-y) := by
  rw [Bound,neg_mul]
  exact Short.neg hy

theorem Bound.mul (hy : Bound D H b y) (hz : Bound D H c z) :
    Bound D H (b+c) (y*z) := by
  rw [Bound,pow_add,mul_mul_mul_comm,Nat.mul_add]
  exact Short.mul hy hz

theorem Bound.add (hy : Bound D H b y) (hz : Bound D H b z) (hD : D ≤ 2^H) :
    Bound D H (b+1) (y+z) := by
  rw [Bound,pow_succ,← mul_assoc,add_mul y z,Nat.mul_succ,
    show (H+1)*b+(H+1) = (H+1)*b+1+H by omega]
  exact (Short.add hy hz).mul (Short.nat hD)

theorem Common.term (hx : Common x D H) (t : Tm) (ht : t.light = true) :
    Bound D H t.weight (t.eval x) := by
  induction t with
  | var i =>
    rw [Tm.weight,Tm.eval,Bound,pow_one,Nat.mul_one]
    exact (hx.scaled i).mono (Nat.le_succ _)
  | zero =>
    simp only [Tm.weight,Tm.eval,Bound,Nat.mul_zero,zero_mul]
    exact ⟨0,by decide,by simp⟩
  | one =>
    simp only [Tm.weight,Tm.eval,Bound,Nat.mul_zero,pow_zero,one_mul]
    exact ⟨1,by decide,by simp⟩
  | neg t ih =>
    rw [Tm.eval,Tm.weight]
    exact (ih ht).neg
  | inv t ih => cases ht
  | mul t s ih jh =>
    rw [Tm.light,Bool.and_eq_true] at ht
    rw [Tm.eval,Tm.weight]
    exact (ih ht.1).mul (jh ht.2)
  | add t s ih jh =>
    rw [Tm.light,Bool.and_eq_true] at ht
    rw [Tm.eval,Tm.weight]
    exact ((ih ht.1).mono hx.bound (le_max_left _ _)).add
      ((jh ht.2).mono hx.bound (le_max_right _ _)) hx.bound

theorem Common.integral (hx : Common x D H) (hy : Integral x b y) :
    Bound D H b y := by
  obtain ⟨t,ht,hb,rfl⟩ := hy
  exact (hx.term t ht).mono hx.bound hb

end RationalExp
end Rank2.Synth
