import NR15.Root.MileagePrice

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mileage
open NR53 Real Finset NR15.Root.Vault
open NR15.Root.Board.Phase
variable {R N G m q W a b t k i j w y d u r : ℕ} {ε z p : ℝ}

theorem crossing (p : Crossed R G W) : (R:ℝ)*G ≤ √(R:ℝ)*W := by
  have h : R*G^2 ≤ W^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc
      _ = R^3 * G^6 := by ring
      _ ≤ R^3 * G^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p.limit (by decide))
      _ ≤ W^6 := p.crossed
      _ = _ := by ring
  have e : √(R:ℝ)*G ≤ W := by
    have r := sqrt_le_iff.mpr (And.intro (Nat.cast_nonneg (α:=ℝ) W) (show
      (R:ℝ)*G^2 ≤ (W:ℝ)^2 by exact_mod_cast h))
    rwa [sqrt_mul (by positivity),sqrt_sq (by positivity)] at r
  have z := mul_le_mul_of_nonneg_left e (sqrt_nonneg (R:ℝ))
  rwa [← mul_assoc,mul_self_sqrt (by positivity)] at z

namespace Scale
variable (s : Scale N R G ε)
include s

theorem fare (p : 0 < W) (e : t ≤ N) :
    (G:ℝ)*fullFare R G W t ε ≤ 64*unit N R ε*load R G W := by
  have a := Short.price_le s.pos s.rounds .factor (Bands.count N R)
    (Short.price (Short.level R G) (Short.width R W)) ε
  have c := a.trans ((Short.cover_light s.pos s.rounds p _ _).trans
    (Short.bound (Nat.zero_lt_of_lt s.pos) s.room G W ε))
  rw [fullFare,Short.fee]
  apply le_trans _ (c.trans_eq (by unfold unit load; ring))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (by unfold Short.single; positivity)
  have d : Bands.count t R ≤ Bands.count N R :=
    Nat.add_le_add_right (Nat.div_le_div_right e) _
  linarith [show (Bands.count t R:ℝ) ≤ Bands.count N R by exact_mod_cast d,
    Nat.cast_nonneg (α:=ℝ) (Bands.count t R)]

theorem toll_early (b : m+1 ≤ R) (e : t+1 ≤ N) (r : a ≤ N) (p : Crossed R G W) :
    (G:ℝ)*(toll ε a R G m W t true:ℝ) ≤
      70 * unit N R ε * load R G W := by
  have y := s.fare p.nonempty e
  have z := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
    (show 0 ≤ fullFare R G W (t+1) ε by unfold fullFare Short.fee Short.single; positivity)).le
    (Nat.cast_nonneg (α:=ℝ) G)
  have u := mul_le_mul_of_nonneg_left (s.overhead (Nat.succ_pos _) b e r)
    (Nat.cast_nonneg (α:=ℝ) G)
  have x := mul_le_mul_of_nonneg_left
    ((crossing p).trans (show √(R:ℝ)*W ≤ load R G W from
      le_add_of_nonneg_left (by positivity))) (unit_nonneg N R ε)
  simp only [toll,ite_true]
  push_cast at *
  linarith only [u,y,z,x]

end Scale

end NR15.Root.Mileage
