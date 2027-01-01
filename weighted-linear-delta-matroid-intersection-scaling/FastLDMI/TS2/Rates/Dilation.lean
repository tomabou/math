import FastLDMI.TS2.Rates.Factory

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Rates
open Numeric.Dispatch Scaling
set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {N a m h c E T n k l i b r u v f M H L C D : ℕ}
  {δ γ ε : ℝ} {q : Global.Arithmetic δ}

namespace Growth
variable {g : ℕ → ℕ}

theorem bits12 (p : 0 < N) : bits (12*N) ≤ 5*bits N := by
  have g := bits_pos N
  have t : 12*N < 2^(4+bits N) := by rw [pow_add];have := bits_cover N;omega
  have b : 0 < 12*N := by omega
  have h := mt (bits_test b (4+bits N)).mpr t.not_ge
  omega

theorem scale (x : Global.Series g δ) :
    Global.Series (fun n => g (12*n)) δ := by
  obtain ⟨k,A,h⟩ := x
  have v := (h 1 (by decide)).positive
  refine ⟨k,A*12^δ*5^k,?_⟩
  intro N p
  have b := h (12*N) (by omega)
  refine ⟨by positivity,b.nonneg,b.le.trans ?_⟩
  push_cast
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  have r : (bits (12*N):ℝ) ≤ 5*bits N := by exact_mod_cast bits12 p
  calc
    _ ≤ A*(12^δ*(N:ℝ)^δ)*(5*bits N:ℝ)^k := by gcongr
    _ = _ := by rw [mul_pow];ring

open Gliding

theorem launch (q : Global.Arithmetic δ) :
    Global.Series (fun n => Epoch.rate q.menu δ (12*n)) (δ+δ) := by
  have y : Global.Series (Epoch.rate q.menu δ) δ := by
    refine (q.weak_ok.factor 30).mono ?_
    intro n _
    unfold Epoch.rate Arithmetic.weak Weak.fare Flight.rate
    omega
  exact (scale y).extend (le_add_of_nonneg_right y.nonneg)

end Growth

end Rates
end
end FastLDMI.TS2
