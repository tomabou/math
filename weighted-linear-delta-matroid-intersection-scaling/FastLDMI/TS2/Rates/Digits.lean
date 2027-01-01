import FastLDMI.TS2.Rates.Request
import FastLDMI.External.Index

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

namespace Scalar
open Pulse (ref plus minus bind_val bind_time ref_val ref_time test test_val test_time)

/-- Count doublings until the first power strictly above the input.
The counter is only a guard. Unused fuel incurs no charge. -/
def count (n : ℕ) : ℕ → ℕ → Pulse ℕ
  | 0, _ => ref 0
  | j+1, w => do
    let good ← Pulse.le w n
    test good (fun _ => do
      let x ← plus w w
      let _ ← minus (j+1) 1
      let b ← count n j x
      plus b 1) (fun _ => ref 0)

theorem count_spec (p : 0 < n) (d : k ≤ bits n) (g : bits n ≤ k+b) :
    (count n b (2^k)).val = bits n-k ∧ (count n b (2^k)).time ≤ 30*(bits n-k)+10 := by
  induction b generalizing k with
  | zero => simp only [count,ref_val,ref_time];omega
  | succ b ih =>
    rw [count]
    simp only [bind_val,bind_time,Pulse.le,test_val,test_time,decide_eq_true_eq,
      bits_test p,ref_val,ref_time,plus,minus]
    split
    · obtain ⟨h,t⟩ := ih (k:=k+1) (by omega) (by omega)
      rw [pow_succ,mul_two] at h t
      omega
    omega

def levels (N : ℕ) := do
  let d ← plus N N
  let k ← count N d 1
  External.scale 1000000 k

theorem levels_spec (p : 0 < N) :
    (levels N).val = depth N ∧ (levels N).time ≤ 50*(depth N+1) := by
  obtain ⟨a,h⟩ := count_spec (k:=0) (b:=N+N) p (Nat.zero_le _) (by have := bits_le p;omega)
  rw [pow_zero,Nat.sub_zero] at a h
  simp only [levels,bind_val,bind_time,plus,a,External.scale_val,External.scale_le,
    depth,largeLimit,true_and]
  omega

end Scalar

end Rates
end
end FastLDMI.TS2
