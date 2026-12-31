import Rank2.Internal.Marker

/-! A rank-one section that vanishes with one external marker has
no round trip. The two sections therefore solve the full system by
adding just one transmitted signal in each direction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Pencil Transfer
variable {K L : Type} [Field K] [Field L] {m : ℕ}
    {a f r : Left m K} {b c g : Right m K} {s t u v w : Support m}
    {C S T W X Y : Mid m K} {x y : Fin m → K} {i j : Fin m} {η : K}

theorem unique (hw : Resolves C X W) (b y : Right m K) (hy : X*(b+C*y) = y) :
    W*b = y := by
  have he := congrArg (fun U => U * (b+C*y)) hw.right
  rw [Matrix.add_mul,Matrix.mul_assoc,hy,Matrix.mul_add,← Matrix.mul_assoc] at he
  exact add_right_cancel he.symm

theorem relay (hs : Resolves C X S) (hc : X*C*T = X*c*r*T)
    (hf : r*T*g = 0) (b : Right m K) (e : Val1 K) :
    X * (b+C*(S*(b+c*(r*T*b))+T*(b+g*e))) = S*(b+c*(r*T*b)) := by
  let h := b+c*(r*T*b)
  have he : X*(C*(T*(b+g*e))) = X*(c*(r*T*b)) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hc]
    rw [Matrix.mul_add,← Matrix.mul_assoc _ g,Matrix.mul_assoc (X*c*r) T g,
      Matrix.mul_assoc (X*c) r (T*g),← Matrix.mul_assoc r,hf,Matrix.mul_zero,Matrix.zero_mul,add_zero]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add C (S*h),Matrix.mul_add X b,Matrix.mul_add X,he]
  rw [← add_assoc,add_right_comm,← Matrix.mul_add,← Matrix.mul_assoc _ C,
    ← Matrix.mul_assoc (X*C) S,← Matrix.add_mul,hs.left]

theorem solve_both (hs : Resolves C X S) (ht : Resolves C Y T)
    (hw : Resolves C (X+Y) W)
    (hc : X*C*T = X*c*r*T) (hg : Y*C*S = Y*g*f*S)
    (hf : r*T*g = 0) (hr : f*S*c = 0) (b : Right m K) :
    W*b = S*(b+c*(r*T*b)) + T*(b+g*(f*S*b)) := by
  apply unique hw
  rw [Matrix.add_mul,relay hs hc hf]
  conv_lhs => rhs; arg 2; rhs; arg 2; rw [add_comm]
  exact congrArg (fun U => S*(b+c*(r*T*b))+U) (relay ht hg hr b (r*T*b))

theorem solve_zero (hs : Resolves C X S) (ht : Resolves C Y T)
    (hw : Resolves C (X+Y) W)
    (hc : X*C*T = X*c*r*T) (hg : Y*C*S = Y*g*f*S)
    (hS : a*S*b = 0 ∧ a*S*c = -(-η • (f*S*b)) ∧ f*S*c = 0)
    (hT : a*T*b = 0 ∧ a*T*g = -(η • (r*T*b)) ∧ r*T*g = 0) :
    a*W*b = 0 := by
  rw [Matrix.mul_assoc,solve_both hs ht hw hc hg hT.2.2 hS.2.2]
  rw [Matrix.mul_add,← Matrix.mul_assoc a S,← Matrix.mul_assoc a T,
    Matrix.mul_add (a*S),Matrix.mul_add (a*T),← Matrix.mul_assoc (a*S) c,← Matrix.mul_assoc (a*T) g,
    hS.1,hT.1,hS.2.1,hT.2.1,zero_add,zero_add,neg_smul,neg_neg,
    Matrix.neg_mul,Matrix.smul_mul,Matrix.smul_mul,unit_comm,add_neg_cancel]

theorem map_vanishes (h : Vanishes a C b s 0) (e : K →+* L) :
    Vanishes (a.map e) (C.map e) (b.map e) s 0 := by
  apply vanishes_of_test
  intro F _ f y hy U hU
  exact h.test (f.comp e) y hy hU

theorem add_disp (hs : ∀ p, u p = (s p || t p)) (hd : ∀ p, s p = true → t p = false)
    (x : Fin m → K) :
    scales (disp s x) + scales (disp t x) = scales (disp u x) := by
  rw [← scales_add]
  congr 1
  funext p
  cases hp : s p
  · simp [disp,hs,hp,variableAt]
  · simp [disp,hs,hp,hd p hp,variableAt]

theorem relay_zero (hc : Cross C c r s t) (hg : Cross C g f t s)
    (hi : s i = true) (hj : t j = true)
    (hm : Marker a C b c f i η) (hn : Marker a C b g r j (-η))
    (hu : ∀ p, u p = (s p || t p)) (hd : ∀ p, s p = true → t p = false)
    (hv : v j = true) (hs : s ≤ v) (hw : w i = true) (ht : t ≤ w)
    (hS : Vanishes a C b v 0) (hT : Vanishes a C b w 0) : Vanishes a C b u 0 := by
  let e := liftHom m K
  let H := of_regular (disp_regular C s 0)
  let J := of_regular (disp_regular C t 0)
  let W := of_regular (disp_regular C u 0)
  have hx := disp_supported s (0 : Fin m → K)
  have hy := disp_supported t (0 : Fin m → K)
  have h₁ := (hn.map e).response (hg.map e) (hc.map e) hj hv hs H hx (map_vanishes hS e)
  have h₂ := (hm.map e).response (hc.map e) (hg.map e) hi hw ht J hy (map_vanishes hT e)
  rw [map_neg] at h₁
  have h₃ := (hc.map e).apply (mask_scales s hx) (mask_solve J hy)
  have h₄ := (hg.map e).apply (mask_scales t hy) (mask_solve H hx)
  rw [← add_disp hu hd] at W
  rw [Vanishes,← scales_disp,← add_disp hu hd]
  exact solve_zero H J W h₃ h₄ h₁ h₂

end Rank2.Internal.Cut

