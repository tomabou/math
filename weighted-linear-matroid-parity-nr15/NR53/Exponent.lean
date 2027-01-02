import NR53.Formula
import OAI.LinearAlgebra.MatrixExponent.Integral.UpperBound

/-! Extract the two fixed block formulae used in X.1 from a proved
integral rank bound. Casting an integral coefficient identity is valid
over any characteristic. No theorem about a runtime primitive is assumed. -/
set_option autoImplicit false
namespace NR53.Formula
open OAI.LinearAlgebra.MatrixExponent
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)
variable {F : Type} [Field F]

theorem restrict_integral {m n b q h R : ℕ}
    (hi : q ≤ m) (hj : q ≤ n) (hk : h ≤ b) (hr : Integral.Rank ℤ m n b R) :
    Nonempty (Formula F q h R) := by
  obtain ⟨A,B,C,law⟩ := hr
  let i := Fin.castLE hi
  let j := Fin.castLE hj
  let k := Fin.castLE hk
  refine ⟨⟨fun l x => (A l (i x.1,k x.2) : F),
    fun l y => (B l (k y.1,j y.2) : F),
    fun l z => (C l (i z.1,j z.2) : F),?_⟩⟩
  intro x y z
  have h₀ := congrArg (fun u : ℤ => (u : F))
    (law (i x.1,k x.2) (k y.1,j y.2) (i z.1,j z.2))
  simpa [Int.cast_sum,Int.cast_mul,i,j,k,Fin.ext_iff,apply_ite] using h₀

private theorem one (q : ℕ) : Integral.side q 1 = q := by
  simp [Integral.side,Rectangle.side]

private theorem two (q : ℕ) : Integral.side q 2 = q^2 := by
  rw [Integral.side,Rectangle.side,Real.rpow_two,← Nat.cast_pow,Nat.ceil_natCast]

theorem square (F : Type) [Field F] (ε : ℝ) (pos : 0 < ε) :
    ∃ q R : ℕ, 2 ≤ q ∧ Nonempty (Formula F q q R) ∧
      (R:ℝ) < (q:ℝ) ^ ((9:ℝ)/4 + ε) := by
  have hu : U 1 1 1 = 9/4 := by norm_num [U,benchmark]
  have lt : U 1 1 1 < 9/4 + ε := by rw [hu]; exact lt_add_of_pos_right _ pos
  obtain ⟨q,i,j,k,R,hq,hi,hj,hk,hr,le⟩ :=
    Integral.witness (by norm_num) (by norm_num) (by norm_num) lt
  rw [one] at hi hj hk
  exact ⟨q,R,hq,restrict_integral hi hj hk hr,le⟩

theorem rectangular (F : Type) [Field F] (ε : ℝ) (pos : 0 < ε) :
    ∃ h R : ℕ, 2 ≤ h ∧ Nonempty (Formula F (h^2) h R) ∧
      (R:ℝ) < ((h^2:ℕ):ℝ) ^ ((2:ℝ) + ε) := by
  have hu : U 2 2 1 = 4 := by norm_num [U,benchmark]
  have lt : U 2 2 1 < 2*(2+ε) := by rw [hu]; linarith
  obtain ⟨h,i,j,k,R,hh,hi,hj,hk,hr,le⟩ :=
    Integral.witness (by norm_num) (by norm_num) (by norm_num) lt
  rw [two] at hi hj
  rw [one] at hk
  refine ⟨h,R,hh,restrict_integral hi hj hk hr,?_⟩
  rw [Real.rpow_mul (Nat.cast_nonneg h),Real.rpow_two] at le
  simpa using le

end NR53.Formula
