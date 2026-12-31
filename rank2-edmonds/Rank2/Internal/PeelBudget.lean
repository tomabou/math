import Rank2.Catch.Break

/-!
# Overall cost of a failed-equation search

All work apart from calls to the vector evaluator is O(m).
In particular, the logarithmically many charged binary dispatches fit
this bound, without requiring any fast predecessor data structure.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Chase
open History Internal Large Large.Flow
variable {m n k w h h' : ℕ} {K : Type} [Field K] [DecidableEq K]
  {l : Log m K} {g : Gauge K} {W : Wire} {x₀ : W K}
  {raw : Code W (Flat.Weights m)} {val : Line m → Code W Scalar}
  {v : Line m → K} {e : Line m}

def seekW (m w : ℕ) := (depth m+1)*(2*w)+6000*(m+1)

namespace Paid

theorem quadratic (j : ℕ) : (j+1)^2 ≤ 3*2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ 2 j]
    match j with
    | 0 => decide
    | 1 => decide
    | j+2 =>
      calc
        _ ≤ 2*(j+2+1)^2 := by ring_nf;omega
        _ ≤ 2*(3*2^(j+2)) := Nat.mul_le_mul_left 2 ih
        _ = _ := by ring

theorem depth_sq (m : ℕ) : (depth m)^2 ≤ 6*m+3 := by
  by_cases hm : 2*m = 0
  · simp [depth,hm]
  have hu := Nat.pow_log_le_self 2 hm
  exact (quadratic _).trans (by omega)

def walkW (m w : ℕ) := 3*depth m + ((depth m+1)*testW m w+104*m+6*depth m)

theorem budget (m w : ℕ) : loadW m + walkW m w ≤ seekW m w := by
  have ht : depth m ≤ 2*m+1 := Nat.succ_le_succ (Nat.log_le_self ..)
  have hh := depth_sq m
  unfold walkW loadW seekW testW
  nlinarith

end Paid
end Rank2.Local.Chase
