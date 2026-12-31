import Rank2.Complete.Bridge
import Rank2.Complete.Binary

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.Complete
open UniformResult OnlineExtension Polynomial

variable {ε : ℝ}

theorem both (h : OnlineLoop.Given) (hε : 0 < ε) :
    ∃ (f : Program) (A : ℝ), 0 < A ∧ f.Checked ε ∧
      ∀ full, Stable (f.run full) ∧ Binary (f.run full) ∧
        Statement (f.run full) full (fun n p m => A * cost ε full n p m) := by
  obtain ⟨f,A,hA,hf,hv⟩ := standard h hε
  exact ⟨f,A,hA,hf,fun full =>
    ⟨(hv full).1,binary (full:=full) hε hA (hv full).2,(hv full).2⟩⟩

variable {n p m : ℕ} {full : Bool} {H : ℝ}

theorem exponent_bound (ε : ℝ) (full : Bool) : 9/4+ε ≤ Assembly.exponent full ε := by
  unfold Assembly.exponent
  split <;> linarith

theorem balanced_cost (hε : 0 < ε) (hH : 0 < H)
    (hn : (extent n p m:ℝ) ≤ H * width m) :
    cost ε full n p m ≤
      (H^(9/4+ε)+1) * (width m:ℝ)^(Assembly.exponent full ε) := by
  rw [cost,add_mul,one_mul]
  apply add_le_add_left
  have h := Real.rpow_le_rpow (by positivity) hn (by linarith : (0:ℝ) ≤ 9/4+ε)
  rw [Real.mul_rpow hH.le (by positivity)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Resize.width_power (exponent_bound ε full) m)
    (by positivity))

theorem overall_cost (hε : 0 < ε) (full : Bool) (n p m : ℕ) :
    cost ε full n p m ≤ 2 * (extent n p m:ℝ)^(Assembly.exponent full ε) := by
  have h : (1:ℝ) ≤ extent n p m := by
    exact_mod_cast (show 1 ≤ extent n p m by unfold extent;omega)
  have hm : (width m:ℝ) ≤ extent n p m := by
    exact_mod_cast (show width m ≤ extent n p m by unfold width extent;omega)
  rw [two_mul]
  exact add_le_add (Real.rpow_le_rpow_of_exponent_le h (exponent_bound ε full))
    (Real.rpow_le_rpow (by positivity) hm ((by linarith : (0:ℝ) ≤ 9/4+ε).trans
      (exponent_bound ε full)))

end Rank2.Complete

