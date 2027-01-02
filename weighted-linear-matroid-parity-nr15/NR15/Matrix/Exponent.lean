import NR15.Matrix.Formula
import OAI.LinearAlgebra.MatrixExponent.Integral.UpperBound

/-! Extract the two fixed block formulae used in X.1 from a proved
integral rank bound. Casting an integral coefficient identity is valid
over any characteristic. No theorem about a runtime primitive is assumed. -/
set_option autoImplicit false
namespace NR15.Rect.TensorRule
open OAI.LinearAlgebra.MatrixExponent
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)
variable {F : Type} [Field F]

theorem restrict_integral {m n b q h w R : ℕ}
    (hi : q ≤ m) (hj : w ≤ n) (hk : h ≤ b) (hr : Integral.Rank ℤ m n b R) :
    Nonempty (TensorRule F q h w R) := by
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

theorem integral_side (q d : ℕ) : Integral.side q d = q^d := by
  rw [Integral.side,Rectangle.side,Real.rpow_natCast,← Nat.cast_pow,Nat.ceil_natCast]

theorem from_exponents (F : Type) [Field F] {a b c : ℕ} {s : ℝ}
    (lt : U a b c < s) :
    ∃ q R : ℕ, 2 ≤ q ∧ Nonempty (TensorRule F (q^a) (q^c) (q^b) R) ∧
      (R:ℝ) < (q:ℝ)^s := by
  obtain ⟨q,i,j,k,R,hq,hi,hj,hk,hr,le⟩ :=
    Integral.witness (by positivity) (by positivity) (by positivity) lt
  rw [integral_side] at hi hj hk
  exact ⟨q,R,hq,restrict_integral hi hj hk hr,le⟩

theorem pairs {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    max (a + b) (max (a + c) (c + b)) ≤ U a b c := by
  have base {x y z : ℝ} (u : 0 ≤ x) (v : 0 ≤ y) (w : 0 ≤ z) :
      x+y ≤ benchmark x y z := le_add_of_nonneg_right (by positivity)
  unfold U
  simp only [max_le_iff, le_min_iff]
  split
  · have := base ha hb hc
    grind
  · split
    · have := base hb hc ha
      grind
    · have := base hc ha hb
      grind

end NR15.Rect.TensorRule
