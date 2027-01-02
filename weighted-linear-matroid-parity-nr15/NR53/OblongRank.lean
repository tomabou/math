import NR53.OblongCover

/-! Extract a formula with aspect ratio b/a from the integral rank theorem. The scalar identity is valid in every characteristic. -/
set_option autoImplicit false
namespace NR53.Oblong
open Finset
variable {F : Type} [Field F] [DecidableEq F] {q h R : ℕ} {s : ℝ} {I : Type*}
  {n t : I → ℕ} {A B : I → Grid F}

open OAI.LinearAlgebra.MatrixExponent
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)

omit [DecidableEq F] in
theorem restrict_integral {m n b q h R : ℕ}
    (hi : q ≤ m) (hj : h ≤ n) (hk : q ≤ b) (hr : Integral.Rank ℤ m n b R) :
    Nonempty (Oblong F q h R) := by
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

private theorem exact_side (q k : ℕ) : Integral.side q k = q^k := by
  rw [Integral.side,Rectangle.side,Real.rpow_natCast,← Nat.cast_pow,Nat.ceil_natCast]

theorem aspect {a b : ℝ} (p : 0 < a) (l : a ≤ b) :
    U a b a = a+b+a^2/(4*b) := by
  have e : 0 < b := p.trans_le l
  rw [U,min_eq_left l,ite_eq_left le_rfl,benchmark,
    show (a+b)*a-a*b = a^2 by ring,max_eq_left (by positivity)]
  field_simp

theorem witness (F : Type) [Field F] {a b : ℕ} (p : 0 < a) (l : a ≤ b)
    (e : 2 + a/(4*(b:ℝ)) < s) :
    ∃ u R : ℕ, 2 ≤ u ∧ Nonempty (Oblong F (u^a) (u^b) R) ∧
      (R:ℝ) < wideTime s (u^a) (u^b) := by
  have ap : (0:ℝ) < a := by exact_mod_cast p
  have bp : (a:ℝ) ≤ b := by exact_mod_cast l
  have z : (0:ℝ) < b := ap.trans_le bp
  have g : U a b a < (a:ℝ)*(s-1)+b := by
    rw [aspect ap bp]
    have h := mul_lt_mul_of_pos_left e ap
    rw [mul_add,← mul_div_assoc,← sq] at h
    linarith only [h]
  obtain ⟨u,i,j,k,R,hu,hi,hj,hk,hr,w⟩ :=
    Integral.witness ap.le z.le ap.le g
  rw [exact_side] at hi hj hk
  refine ⟨u,R,hu,restrict_integral hi hj hk hr,?_⟩
  unfold wideTime
  rw [Real.rpow_add (by exact_mod_cast (by omega : 0 < u)),
    Real.rpow_natCast_mul (by positivity),Real.rpow_natCast] at w
  rwa [Nat.cast_pow,Nat.cast_pow]

end NR53.Oblong
