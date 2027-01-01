import FastLDMI.TS2.Rates.Dilation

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

def enlarged (γ δ : ℝ) (N : ℕ) :=
  ⌈(γ * (1000000000000:ℝ)^δ)*(N:ℝ)^(δ+δ)⌉₊

def price (q : Global.Arithmetic δ) (N : ℕ) :=
  enlarged q.schur δ N + (100 + 2*enlarged q.menu δ N)

theorem bound (p : 0 < N) (s : 0 < γ) (h : 0 ≤ δ) (l : n ≤ 1000000000000*N^2) :
    TimeSplit.factor γ δ n ≤ enlarged γ δ N := by
  apply Nat.ceil_mono
  have t : (n:ℝ) ≤ 1000000000000*N^2 := by exact_mod_cast l
  calc
    _ ≤ γ*(1000000000000*(N:ℝ)^2)^δ := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity),sq,Real.mul_rpow
        (Nat.cast_nonneg _) (Nat.cast_nonneg _),Real.rpow_add (by positivity : 0 < (N:ℝ))]
      ring

theorem enlarged_ok (s : 0 < γ) (h : 0 ≤ δ) : Series (enlarged γ δ) (δ+δ) :=
  Series.ceiling (by positivity) (by positivity)

theorem price_ok (q : Global.Arithmetic δ) : Series (price q) (δ+δ) :=
  (enlarged_ok q.valid.schur.pos q.fleet.sign).together
    (((enlarged_ok q.valid.menu.pos q.fleet.sign).factor 2).initial 100)

theorem matrix (q : Global.Arithmetic δ) (p : 0 < N) (e : n ≤ 1000000000000*N^2) :
    TimeSplit.factor q.schur δ n ≤ price q N ∧ TimeSplit.fee q.menu δ n ≤ price q N := by
  have t := bound p q.valid.schur.pos q.fleet.sign e
  have v := bound p q.valid.menu.pos q.fleet.sign e
  unfold price TimeSplit.fee
  omega

end Growth

end Rates
end
end FastLDMI.TS2
