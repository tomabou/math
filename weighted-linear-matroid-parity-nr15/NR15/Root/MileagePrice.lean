import NR15.Root.Mileage

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mileage
open NR53 Real Finset NR15.Root.Vault
open NR15.Root.Board.Phase
variable {R N G m q W a b t k i j w y d u r : ℕ} {ε z p : ℝ}

theorem effort_cases (p : 0 < m) (q R : ℕ) :
    1 ≤ effort R m q ∧ (m:ℝ) + q ≤ effort R m q := by
  have y : (1:ℝ) ≤ m := by exact_mod_cast p
  have b : 1 ≤ √(m:ℝ) := by simpa using sqrt_le_sqrt y
  have z : (m:ℝ) + q ≤ effort R m q :=
    le_trans (add_le_add_right
      (le_mul_of_one_le_right (by positivity) b) (m:ℝ))
      (le_add_of_nonneg_right (by positivity))
  exact ⟨(y.trans (le_add_of_nonneg_right (by positivity))).trans z,z⟩

namespace Scale
variable (s : Scale N R G ε)
include s

theorem menu_bound (p : 0 < m) (h : m ≤ R) (e : t ≤ N) (q : ℕ) :
    (menu ε m q t:ℝ) ≤ 8 * unit N R ε * effort R m q := by
  have b := effort_cases p q R
  have x := add_le_add (s.sampling_bound h e q) (s.wide_bound p h e)
  rw [← mul_add] at x
  have y : ((t:ℝ)+1)*((q:ℝ)+m+1) ≤ 2*unit N R ε * (2*effort R m q) := by
    apply mul_le_mul _ _ (by positivity) (by linarith [s.one])
    · linarith only [s.one,s.le_unit,(Nat.cast_le (α:=ℝ)).mpr e]
    linarith only [b.1,b.2]
  have l := Nat.ceil_lt_add_one (show 0 ≤ forming ε m q t by
    unfold forming sampling wideTime; positivity)
  have u := one_le_mul_of_one_le_of_one_le s.one b.1
  unfold menu
  push_cast
  unfold forming at l ⊢
  unfold effort at *
  linarith only [x,y,l,u]

theorem overhead (p : 0 < m) (h : m ≤ R) (e : t ≤ N)
    (r : a ≤ N) :
    ((m:ℝ)*t + 2*a + 3) ≤ 6 * unit N R ε * R := by
  have u : (1:ℝ) ≤ unit N R ε * R := one_le_mul_of_one_le_of_one_le s.one s.rp
  have y := (Nat.cast_le.mpr r).trans (s.le_unit.trans <|
    le_mul_of_one_le_right (unit_nonneg ..) s.rp)
  have z := mul_le_mul (Nat.cast_le.mpr h) ((Nat.cast_le.mpr e).trans s.le_unit)
    (by positivity) (by positivity)
  linarith only [u,y,z]

theorem toll_bound (b : m+1 ≤ R) (e : t+1 ≤ N) (r : a ≤ N) (q : ℕ) :
    (toll ε a R G m q t false:ℝ) ≤
      8 * unit N R ε * ((R:ℝ) + √(R:ℝ)*q) := by
  have x : draw (m+1) q ≤ (R:ℝ) + √(R:ℝ)*q := by
    unfold draw
    rw [mul_comm (√(R:ℝ))]
    exact add_le_add (Nat.cast_le.mpr b)
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr b)) (by positivity))
  have y := (s.sampling_bound b e q).trans
    (mul_le_mul_of_nonneg_left x (unit_nonneg ..))
  have z := Nat.ceil_lt_add_one (show 0 ≤ sampling ε (m+1) q (t+1) by
    unfold sampling; positivity)
  have u := s.overhead (Nat.succ_pos _) b e r
  have h : 0 ≤ unit N R ε * (R + √(R:ℝ)*q) := by unfold unit; positivity
  simp only [toll,Bool.false_eq_true,ite_false]
  push_cast at *
  linarith only [u,y,z,h,
    show 0 ≤ unit N R ε * √(R:ℝ)*q by unfold unit; positivity]

end Scale

end NR15.Root.Mileage
