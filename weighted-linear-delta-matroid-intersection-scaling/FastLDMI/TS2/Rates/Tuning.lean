import FastLDMI.TS2.Rates.Digits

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

def rows (m : ℕ) := 16*m+8
def quarter (a : ℕ) := root (root a)
def eighth (a : ℕ) := root (quarter a)
def stride (m : ℕ) := root (rows m)*eighth (rows m)

namespace Scalar
open Pulse (ref plus minus bind_val bind_time ref_val ref_time test test_val test_time)

def rounded (n : ℕ) := do
  let y ← External.root n
  plus y 1

theorem rounded_val (n : ℕ) : (rounded n).val = root n := by
  simp only [rounded,bind_val,External.root_val,plus,root]

theorem rounded_time (n : ℕ) : (rounded n).time ≤ 60*n+22 := by
  simp only [rounded,bind_time,plus]
  have := External.root_le n
  omega

def size (m : ℕ) := do
  let y ← External.scale 16 m
  let n ← plus y 8
  let x ← rounded n
  let b ← rounded x
  let c ← rounded b
  External.scale x c

theorem size_val (m : ℕ) : (size m).val = stride m := by
  simp only [size,bind_val,External.scale_val,plus,rounded_val,stride,eighth,quarter,rows]

theorem size_time (m : ℕ) : (size m).time ≤ 4000*(m+1) := by
  simp only [size,bind_time,bind_val,plus,External.scale_val,External.scale_le,
    rounded_val]
  have a (n : ℕ) : root n ≤ n + 1 := Nat.succ_le_succ (Nat.sqrt_le_self _)
  have b := rounded_time (16*m+8)
  have c := rounded_time (root (16*m+8))
  have d := rounded_time (root (root (16*m+8)))
  have f := a (16*m+8)
  have g := a (root (16*m+8))
  have h := a (root (root (16*m+8)))
  omega

def tune (N m : ℕ) := do
  let x ← levels N
  let y ← size m
  Pulse.join x y

theorem tune_spec (p : 0 < N) (m : ℕ) :
    (tune N m).val = (depth N,stride m) ∧
      (tune N m).time ≤ 50*(depth N+1)+4000*(m+1)+6 := by
  obtain ⟨t,k⟩ := levels_spec p
  simp only [tune,bind_val,bind_time,Pulse.join,t,size_val,true_and]
  have := size_time m
  omega

end Scalar

end Rates
end
end FastLDMI.TS2
