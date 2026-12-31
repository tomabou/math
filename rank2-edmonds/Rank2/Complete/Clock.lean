import Rank2.UniformResult.Strict
import Rank2.Dense.Precision
import Rank2.Precision.Execution

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.Complete
open UniformResult OnlineExtension Polynomial

variable {ε : ℝ}

variable {A : ℝ} {n p m w L D j : ℕ} {full : Bool}

/-- Polynomial majorant for either representation, even when a dimension
is too large to charge linearly to the binary length of an empty input. -/
theorem clock (hε : 0 < ε) (ha : 0 < A) :
    ∃ D j : ℕ, ∀ (full : Bool) (n p m w : ℕ),
      (w:ℝ) ≤ A * cost ε full n p m →
      800*((m+1)*n*p)+400*extent n p m+w ≤ D * (extent n p m)^j := by
  obtain ⟨j,hj⟩ := exists_nat_ge ((7:ℝ)/2 + ε)
  obtain ⟨d,hd⟩ := exists_nat_ge (2*A)
  refine ⟨1200+d,j,fun full n p m w hw => ?_⟩
  let N := extent n p m
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by unfold N extent;omega)
  have hz : 3 ≤ j := by
    exact_mod_cast (show (3:ℝ) ≤ (j:ℝ) by linarith)
  have he : Assembly.exponent full ε ≤ (j:ℝ) := by
    unfold Assembly.exponent
    split <;> linarith
  have hm : (width m:ℝ) ≤ N := by
    exact_mod_cast (show width m ≤ N by unfold N width extent;omega)
  have h₁ : (N:ℝ)^(9/4+ε) ≤ (N:ℝ)^j := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have h₂ : (width m:ℝ)^(Assembly.exponent full ε) ≤ (N:ℝ)^j := by
    rw [←Real.rpow_natCast]
    exact (Resize.width_power he m).trans
      (Real.rpow_le_rpow (by positivity) hm (by positivity))
  have ht : w ≤ d*N^j := by
    have h : (w:ℝ) ≤ d*(N:ℝ)^j :=
      hw.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) ha.le).trans
        ((show A*((N:ℝ)^j+(N:ℝ)^j) = 2*A*(N:ℝ)^j by ring).le.trans
          (mul_le_mul_of_nonneg_right hd (by positivity))))
    exact_mod_cast h
  have h₃ : (m+1)*n*p ≤ N^j := by
    refine le_trans (b:=N^3) ?_ (Nat.pow_le_pow_right (by unfold N extent;omega) hz)
    rw [show 3 = 2+1 by decide,pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by unfold N extent;omega)
      (by unfold N extent;omega)) (by unfold N extent;omega)
  have h₄ : N ≤ N^j := Nat.le_self_pow (by omega) _
  rw [Nat.add_mul 1200]
  change 800*((m+1)*n*p)+400*N+w ≤ 1200*N^j+d*N^j
  omega

theorem clock_bits (hd : (2+n+p+m).size ≤ L+3)
    (hw : w ≤ D*(extent n p m)^j) :
    w.size ≤ D.size+(L+3)*j := by
  have he : extent n p m < 2^(L+3) := by
    exact lt_of_le_of_lt (by unfold extent; omega : extent n p m ≤ 2+n+p+m)
      (Nat.size_le.mp hd)
  have hc : D < 2^D.size := Nat.size_le.mp le_rfl
  rw [Nat.size_le,pow_add,pow_mul]
  exact hw.trans_lt <| lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he.le _))
    (Nat.mul_lt_mul_of_pos_right hc (by positivity))

end Rank2.Complete

