import NR15.Root.Grants

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Band


open NR53 Real NR15.Root
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {N R G W i j k h L m n r a b c v w : ℕ} {g l z η x y p ε δ τ ρ : ℝ}


structure Plot (g l z η : ℝ) : Prop where
  ge : 0 ≤ g
  split : 0 ≤ l
  pos : 0 ≤ η
  width : 0 ≤ z
  unit : z ≤ 1
  cap : g + 2*l ≤ 1
  product : g + z ≤ 1 + η
  ordinary : U 1 (1-g-2*l) z ≤ 2+η-g-2*l
  pointer : U (1-g) (1-g-l) z ≤ 2+η-2*g-l

theorem short (s : Short.Chart g z p) (t : 2 ≤ p) :
    Plot g (Short.ell g) z (p-2) := by
  obtain ⟨g₀,z₀,g₁,w,_,_,d,e,_⟩ := s
  unfold Short.mu Short.ell at *
  constructor <;> linarith

open Short (blend triangle)

theorem mix {u v : ℝ}
    (t : Plot g l (1/2) (g/2)) (s : Plot x y (1/2) (x/2))
    (p₁ : 0 ≤ u) (p₂ : 0 ≤ v) (e : u + v = 1) :
    Plot (u*g+v*x) (u*l+v*y) (1/2) ((u*g+v*x)/2) := by
  have f : 0 ≤ g := t.ge
  have f₁ := t.split
  have f₂ := t.cap
  have q₁ := s.ge
  have q₂ := s.split
  have q₃ := s.cap
  have c₁ : 0 ≤ u*g+v*x := by positivity
  have c₂ : 0 ≤ u*l+v*y := by positivity
  have c₃ : u*g+v*x+2*(u*l+v*y) ≤ 1 := by
    linarith only [e,mul_le_mul_of_nonneg_left f₂ p₁,mul_le_mul_of_nonneg_left q₃ p₂]
  refine ⟨c₁,c₂,by positivity,by norm_num,by norm_num,c₃,by linarith,?_,?_⟩
  · have d := triangle p₁ p₂ (le_refl 0) (by norm_num) (by linarith) (by norm_num)
      (by norm_num) (by linarith) (by norm_num) (by norm_num) (by linarith) (by norm_num)
      t.ordinary s.ordinary t.ordinary
    convert d using 2
    all_goals first | rfl | unfold blend;linarith
  have d := triangle p₁ p₂ (le_refl 0) (by linarith) (by linarith) (by norm_num)
    (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith) (by norm_num)
    t.pointer s.pointer t.pointer
  convert d using 2
  all_goals first | rfl | unfold blend;linarith

theorem point₀ : Plot 0 0 (1/2) (0/2) := by
  constructor <;> norm_num [U,benchmark,min_def,max_def]
theorem point₁ : Plot (1/3) (1/6) (1/2) (1/3/2) := by
  constructor <;> norm_num [U,benchmark,min_def,max_def]
theorem point₂ : Plot 1 0 (1/2) (1/2) := by
  constructor <;> norm_num [U,benchmark,min_def,max_def]


end NR15.Band
