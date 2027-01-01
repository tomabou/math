import FastLDMI.Blocking.Exterior

/-!
The two scalars per row used in B11. A residual is a sum of the old
matrix and two outer products. With a nonzero chosen minor it zeros out
both pivot rows and columns, including in the alternating central block.
-/

namespace FastLDMI.Blocking.Root
variable {K X Y : Type} [Field K] {A : X → Y → K} {e f : X} {p q : Y}

def alpha (A : X → Y → K) (e f : X) (p q : Y) (u : X) :=
  minor A u f p q / minor A e f p q

def beta (A : X → Y → K) (e f : X) (p q : Y) (u : X) :=
  minor A e u p q / minor A e f p q

def reduce (A : X → Y → K) (e f : X) (p q : Y) (u : X) (c : Y) :=
  A u c - alpha A e f p q u * A e c - beta A e f p q u * A f c

theorem reduce_e (h : minor A e f p q ≠ 0) (c : Y) : reduce A e f p q e c = 0 := by
  simp [reduce,alpha,beta,div_self h,show minor A e e p q = 0 from cross_self _]

theorem reduce_f (h : minor A e f p q ≠ 0) (c : Y) : reduce A e f p q f c = 0 := by
  simp [reduce,alpha,beta,div_self h,show minor A f f p q = 0 from cross_self _]

theorem reduce_mul (h : minor A e f p q ≠ 0) (u : X) (c : Y) :
    reduce A e f p q u c * minor A e f p q =
      A u c * minor A e f p q - minor A u f p q * A e c - minor A e u p q * A f c := by
  simp only [reduce, alpha, beta, sub_mul, mul_right_comm (_ / _) _ (minor A e f p q),
    div_mul_cancel₀ _ h]

theorem reduce_p (h : minor A e f p q ≠ 0) (u : X) : reduce A e f p q u p = 0 := by
  apply mul_right_cancel₀ h
  rw [reduce_mul h,zero_mul]
  simp only [minor,cross,pairAt]
  ring

theorem reduce_q (h : minor A e f p q ≠ 0) (u : X) : reduce A e f p q u q = 0 := by
  apply mul_right_cancel₀ h
  rw [reduce_mul h,zero_mul]
  simp only [minor,cross,pairAt]
  ring

theorem reduce_untouched {u : X} (a : A u p = 0) (b : A u q = 0) (c : Y) :
    reduce A e f p q u c = A u c := by
  simp [reduce,alpha,beta,minor,cross,pairAt,a,b]

/-- Every two-column minor on surviving rows expands into old minors
on those rows and the two pivot rows. -/
theorem reduce_minor (u v : X) (c d : Y)
    (huv : minor A u v c d = 0) (hue : minor A u e c d = 0)
    (huf : minor A u f c d = 0) (hve : minor A v e c d = 0)
    (hvf : minor A v f c d = 0) (hef : minor A e f c d = 0) :
    minor (reduce A e f p q) u v c d = 0 := by
  let a := alpha A e f p q u
  let b := beta A e f p q u
  let i := alpha A e f p q v
  let j := beta A e f p q v
  simp only [minor,cross,pairAt,reduce] at *
  linear_combination huv - i*hue - j*huf + a*hve + b*hvf + (a*j-b*i)*hef

/-- A one-column consequence of dependence with an eliminated column. -/
theorem reduce_col (u : X) (c d : Y) (z : reduce A e f p q u c = 0)
    (nc : A e c ≠ 0 ∨ A f c ≠ 0)
    (hue : minor A u e c d = 0) (huf : minor A u f c d = 0)
    (hef : minor A e f c d = 0) : reduce A e f p q u d = 0 := by
  simp only [minor,cross,pairAt,reduce] at *
  rcases nc with he|hf
  · apply mul_right_cancel₀ he
    rw [zero_mul]
    linear_combination A e d*z - hue - beta A e f p q u * hef
  · apply mul_right_cancel₀ hf
    rw [zero_mul]
    linear_combination A f d*z - huf + alpha A e f p q u * hef

end FastLDMI.Blocking.Root
