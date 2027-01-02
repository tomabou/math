import NR15.Matrix.Polar
import Mathlib.Tactic.NormNum

/-! Checked interpolation for the short-epoch price, with the two
outer sides in the same order as the runtime interface Rect.dynamic. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Root.Short
open OAI.LinearAlgebra.MatrixExponent.Rectangle
variable {a b c : ℝ}

def blend (a b c x y z : ℝ) := a*x+b*y+c*z

theorem blend_pos {x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ blend a b c x y z := by
  unfold blend; positivity

theorem triangle
    {i j k x y z u v w p q r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h₁ : U i j k ≤ p) (h₂ : U x y z ≤ q) (h₃ : U u v w ≤ r) :
    U (blend a b c i x u) (blend a b c j y v) (blend a b c k z w) ≤ blend a b c p q r := by
  apply Rect.price_le (blend_pos ha hb hc hi hx hu) (blend_pos ha hb hc hj hy hv)
    (blend_pos ha hb hc hk hz hw)
  intro s t m hs ht hm
  have d : 0 ≤ dStar s t m := (add_nonneg hs ht).trans (Rect.arm_le hs ht hm).1
  have l₁ := (Rect.price_load hi hj hk hs ht hm).trans (mul_le_mul_of_nonneg_right h₁ d)
  have l₂ := (Rect.price_load hx hy hz hs ht hm).trans (mul_le_mul_of_nonneg_right h₂ d)
  have l₃ := (Rect.price_load hu hv hw hs ht hm).trans (mul_le_mul_of_nonneg_right h₃ d)
  unfold load blend at *
  linarith only [mul_le_mul_of_nonneg_left l₁ ha,mul_le_mul_of_nonneg_left l₂ hb,
    mul_le_mul_of_nonneg_left l₃ hc]

def ell (g : ℝ) := 3*g/4
def mu (g : ℝ) := 1-g-2*ell g
def price (g q : ℝ) := max (2+g/2) (3/2+q)

structure Chart (g q p : ℝ) : Prop where
  gamma : 0 ≤ g
  low : 1/2 ≤ q
  high : g ≤ 1/5
  volume : g + q ≤ 1
  factor : U 1 q q ≤ p - g
  diagonal : U (1-ell g) (1-ell g) q ≤ p - g - ell g
  ordinary : U 1 (mu g) q ≤ p - (1-mu g)
  pointer : U (1-g) (1-g-ell g) q ≤ p - 2*g - ell g
  outside : 1+q+g+ell g ≤ p
  internal : 3/2+q ≤ p
  kernel : 9/4*q ≤ p-g

theorem Chart.sides {g q p : ℝ} (h : Chart g q p) :
    0 ≤ q ∧ 0 ≤ 1-ell g ∧ 0 ≤ mu g ∧ 0 ≤ 1-g ∧ 0 ≤ 1-g-ell g := by
  obtain ⟨a,b,c,_⟩ := h
  unfold mu ell
  constructor <;> [linarith;constructor <;> [linarith;constructor <;> [linarith;constructor <;> linarith]]]

theorem Chart.mix {g q p h r s t u v : ℝ}
    (x : Chart g q p) (y : Chart h r s) (z : Chart t u v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (one : a+b+c=1) :
    Chart (blend a b c g h t) (blend a b c q r u) (blend a b c p s v) := by
  obtain ⟨xq,xl,xm,xx,xy⟩ := x.sides
  obtain ⟨yr,yl,ym,yx,yy⟩ := y.sides
  obtain ⟨zu,zl,zm,zx,zy⟩ := z.sides
  have i : blend a b c 1 1 1 = 1 := by simp [blend,one]
  have l : 1-ell (blend a b c g h t) = blend a b c (1-ell g) (1-ell h) (1-ell t) := by
    unfold blend ell; linarith
  have m : mu (blend a b c g h t) = blend a b c (mu g) (mu h) (mu t) := by
    unfold mu ell blend; linarith
  have u₁ : 1-blend a b c g h t = blend a b c (1-g) (1-h) (1-t) := by
    unfold blend; linarith
  have u₂ : 1-blend a b c g h t-ell (blend a b c g h t) =
      blend a b c (1-g-ell g) (1-h-ell h) (1-t-ell t) := by
    unfold ell blend; linarith
  have add {i j k n : ℝ} (a₁ : i ≤ n) (b₁ : j ≤ n) (c₁ : k ≤ n) :
      blend a b c i j k ≤ n := by
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left a₁ ha,mul_le_mul_of_nonneg_left b₁ hb,
      mul_le_mul_of_nonneg_left c₁ hc,congrArg (fun x => x*n) one]
  constructor
  · exact blend_pos ha hb hc x.gamma y.gamma z.gamma
  · unfold blend
    linarith only [one,mul_le_mul_of_nonneg_left x.low ha,mul_le_mul_of_nonneg_left y.low hb,
      mul_le_mul_of_nonneg_left z.low hc]
  · exact add x.high y.high z.high
  · convert add x.volume y.volume z.volume using 1
    unfold blend; ring
  · have w := triangle ha hb hc zero_le_one xq xq zero_le_one yr yr zero_le_one zu zu
      x.factor y.factor z.factor
    rw [i] at w
    exact w.trans_eq (by unfold blend; ring)
  · rw [l]
    exact (triangle ha hb hc xl xl xq yl yl yr zl zl zu x.diagonal y.diagonal z.diagonal).trans_eq
      (by unfold blend ell; ring)
  · have w := triangle ha hb hc zero_le_one xm xq zero_le_one ym yr zero_le_one zm zu
      x.ordinary y.ordinary z.ordinary
    rw [i] at w
    rw [m]
    exact w.trans_eq (by unfold blend; linarith)
  · rw [u₂,u₁]
    exact (triangle ha hb hc xx xy xq yx yy yr zx zy zu x.pointer y.pointer z.pointer).trans_eq
      (by unfold blend ell; ring)
  · have ra := mul_le_mul_of_nonneg_left x.outside ha
    have rb := mul_le_mul_of_nonneg_left y.outside hb
    have rc := mul_le_mul_of_nonneg_left z.outside hc
    unfold ell blend at *
    linarith only [ra,rb,rc,one]
  · unfold blend
    linarith only [one,mul_le_mul_of_nonneg_left x.internal ha,
      mul_le_mul_of_nonneg_left y.internal hb,mul_le_mul_of_nonneg_left z.internal hc]
  · unfold blend
    linarith only [mul_le_mul_of_nonneg_left x.kernel ha,mul_le_mul_of_nonneg_left y.kernel hb,
      mul_le_mul_of_nonneg_left z.kernel hc]

end NR15.Root.Short
