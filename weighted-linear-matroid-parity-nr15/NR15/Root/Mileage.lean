import NR15.Root.PhaseOpen
import NR15.Root.Med

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mileage
open NR53 Real Finset NR15.Root.Vault
open NR15.Root.Board.Phase
variable {R N G m q W a b t k i j w y d u r : ℕ} {ε z p : ℝ}

structure Scale (N R G : ℕ) (ε : ℝ) : Prop where
  ample : 4096 ≤ R
  room : R ≤ N
  rounds : 0 < G
  cap : G ≤ R
  slack : 0 < ε

def unit (N R : ℕ) (ε : ℝ) := (N:ℝ)*logFactor R*(R:ℝ)^ε
def load (R G W : ℕ) := (R:ℝ)*√(G:ℝ) + √(R:ℝ)*W
def draw (m q : ℕ) := (m:ℝ) + q*√(m:ℝ)
def effort (R m q : ℕ) := draw m q + (m:ℝ)*√(√(R:ℝ))

theorem unit_nonneg (N R : ℕ) (ε : ℝ) : 0 ≤ unit N R ε := by unfold unit; positivity
theorem load_nonneg (R G W : ℕ) : 0 ≤ load R G W := by unfold load; positivity
theorem effort_nonneg (R m q : ℕ) : 0 ≤ effort R m q := by unfold effort draw; positivity

namespace Scale
variable (s : Scale N R G ε)
include s

theorem pos : 1 < R := by have := s.ample; omega
theorem rp : (1:ℝ) ≤ R := by exact_mod_cast s.pos.le
theorem np : (1:ℝ) ≤ N := s.rp.trans (Nat.cast_le.mpr s.room)
theorem gp : (1:ℝ) ≤ G := by exact_mod_cast s.rounds
theorem rs : 1 ≤ √(R:ℝ) := by simpa using sqrt_le_sqrt s.rp
theorem gs : 1 ≤ √(G:ℝ) := by simpa using sqrt_le_sqrt s.gp
theorem rt : 1 ≤ √(√(R:ℝ)) := by simpa using sqrt_le_sqrt s.rs
theorem le_load : (R:ℝ) ≤ load R G W := (le_mul_of_one_le_right (by positivity) s.gs).trans
  (le_add_of_nonneg_right (by positivity))

theorem f : (1:ℝ) ≤ (R:ℝ)^ε := one_le_rpow s.rp s.slack.le

theorem scale : (N:ℝ)*(R:ℝ)^ε ≤ unit N R ε :=
  mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
    (by exact_mod_cast logFactor_pos R)) (by positivity)

theorem le_unit : (N:ℝ) ≤ unit N R ε :=
  (le_mul_of_one_le_right (by positivity) s.f).trans s.scale

theorem one : 1 ≤ unit N R ε := s.np.trans s.le_unit

theorem scaled (h : m ≤ R) (e : t ≤ N) :
    (m:ℝ)^ε * t ≤ unit N R ε := by
  rw [mul_comm]
  exact le_trans (mul_le_mul (Nat.cast_le.mpr e) (rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr h) s.slack.le) (by positivity) (by positivity)) s.scale

theorem sampling_bound (h : m ≤ R) (e : t ≤ N) (q : ℕ) :
    sampling ε m q t ≤ unit N R ε * draw m q := by
  rw [sampling,mul_assoc,mul_comm _ ((m:ℝ)^ε*t)]
  exact mul_le_mul_of_nonneg_right (s.scaled h e) (by positivity)

theorem wide_bound (p : 0 < m) (h : m ≤ R) (e : t ≤ N) :
    wideTime (9/4+ε) m t ≤ unit N R ε * ((m:ℝ)*√(√(R:ℝ))) := by
  have v : (0:ℝ) < m := by positivity
  have b : (m:ℝ)^(1/4:ℝ) ≤ √(√(R:ℝ)) := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul (by positivity),
      show (1:ℝ)/2*(1/2)=1/4 by norm_num]
    exact rpow_le_rpow v.le (Nat.cast_le.mpr h) (by norm_num)
  rw [wideTime,show (9:ℝ)/4+ε-1=ε+(1+1/4) by ring,rpow_add v,rpow_add v,rpow_one,
    mul_right_comm]
  exact mul_le_mul (s.scaled h e) (mul_le_mul_of_nonneg_left b v.le) (by positivity)
    (unit_nonneg ..)
end Scale

end NR15.Root.Mileage
