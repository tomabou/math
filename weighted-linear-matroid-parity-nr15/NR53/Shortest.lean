import NR53.Flips
import NR53.Digits

/-! O.1. The last overshooting step is not required to satisfy the
distance cap. Apply the bound to all of its predecessors. -/
set_option autoImplicit false
namespace NR53
open Finset
open scoped symmDiff

def harmonic (K n : ℕ) := ∑ i ∈ range n, K/(i+1)

theorem harmonic_pow (K d : ℕ) : harmonic K (2^d) ≤ K*(d+1) := by
  induction d with
  | zero => simp [harmonic]
  | succ d ih =>
    have tail : ∑ i ∈ range (2^d), K/(2^d+i+1) ≤ K := by
      calc
        _ ≤ ∑ _i ∈ range (2^d), K/2^d := sum_le_sum (fun i _ =>
          Nat.div_le_div_left (by omega) (by positivity))
        _ = 2^d * (K/2^d) := by simp
        _ ≤ _ := Nat.mul_div_le K _
    unfold harmonic at *
    rw [pow_succ,Nat.mul_two,sum_range_add,Nat.mul_succ K]
    exact Nat.add_le_add ih tail

theorem harmonic_bound (K n : ℕ) : harmonic K n ≤ 3*K*logFactor n := by
  have h : n ≤ 2^(logFactor n+1) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+2)
    unfold logFactor; omega
  calc
    _ ≤ harmonic K (2^(logFactor n+1)) := sum_le_sum_of_subset (range_mono h)
    _ ≤ K*(logFactor n+1+1) := harmonic_pow K _
    _ ≤ K*(3*logFactor n) := Nat.mul_le_mul_left _ (by have := logFactor_pos n; omega)
    _ = _ := by ring

variable {F : Type} [Field F] {r p : ℕ}

namespace Shortest
variable {A : Mat F r p}
  {B J K H : Selection p} {S T U : Selection r} {L : ℕ} {q : List (Selection p)}

end Shortest
end NR53
