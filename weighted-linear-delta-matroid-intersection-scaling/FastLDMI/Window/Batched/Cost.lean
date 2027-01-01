import FastLDMI.Window.Batched.RangeCost

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM MM.Schur TimeSplit
noncomputable section
namespace Batched
variable {K : Type} [Field K] {n p m b : ℕ} {d : MM.Bank}
  {s k r H : ℕ} {Z : Zones k p} {ε C : ℝ} {u N : ℕ}

def price (C ε : ℝ) (N : ℕ) := 2*TimeSplit.fee C ε N + 300

theorem bound (g : MM.Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    (n : ℕ) (c : Zones.Convex Z) (a : Zones.Bounded Z H)
    (h : 0 < b) (v : H ≤ 2*b) (j : s = b*b) (f : s ≤ N) :
    restrictedRunCost d K b s n Z ≤
      price C ε N * (n+s+k+1) * (k*b+3*(p+s)) := by
  let A := (2*TimeSplit.fee C ε N + 200)*(n+s+k+1)
  have d₁ : ∑ i : Fin (blocks p s), (patchCost d K b s n Z i.val + 3) ≤ A*(k*b+3*(p+s)) := by
    refine le_trans (sum_le_sum (fun i _ => patch_bound g e K Z n i.val h j f)) ?_
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (touches c a v j)
  have t : 0 < s := by rw [j]; positivity
  have p₀ : p+1 ≤ k*b+3*(p+s) := by omega
  have n₀ : n+1 ≤ n+s+k+1 := by omega
  have d₂ : 8 + loopCost n (loopCost p 8) ≤ 100*(n+s+k+1)*(k*b+3*(p+s)) := by
    refine le_trans (b:=100*(n+1)*(p+1)) ?_ (by gcongr)
    unfold loopCost; nlinarith
  unfold restrictedRunCost totalCost price
  unfold A at d₁
  linarith only [d₁,d₂]

def rate (C ε : ℝ) (N : ℕ) := price C ε N * 1000

theorem square (g : MM.Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    {Z : Zones k n} (c : Zones.Convex Z) (a : Zones.Bounded Z H)
    (h : 0 < b) (v : H ≤ 2*b) (j : s = b*b) (f : s ≤ N)
    (t : s ≤ 10*(n+1)) (w : k ≤ 10*(n+1)) :
    restrictedRunCost d K b s n Z ≤ rate C ε N * (n+1) * (k*b+(n+1)) := by
  refine (bound g e K n c a h v j f).trans ?_
  calc
    _ ≤ price C ε N * (21*(n+1)) * (33*(k*b+(n+1))) := by gcongr <;> omega
    _ = price C ε N * (21*33) * (n+1) * (k*b+(n+1)) := by ring
    _ ≤ _ := by unfold rate; gcongr; norm_num

end Batched

end
end FastLDMI.Gliding
