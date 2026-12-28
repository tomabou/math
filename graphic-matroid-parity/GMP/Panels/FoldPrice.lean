import GMP.Panels.InnerEqual

/-!
# An integer statistic at each complementary pair of levels

Centred values eliminate internal auxiliary pairs on the last
date even if they were omitted by the selected arms.
-/

namespace GMP.Panels.FoldPrice

variable {D j t u v w f p : ℕ}

def tick (D j v : ℕ) : ℤ :=
  (if j ≤ v then 1 else 0) + (if D < j + v then 1 else 0) - 1

def gain (D j t u : ℕ) := tick D j u - tick D j t

theorem monotone (a : t ≤ u) : tick D j t ≤ tick D j u := by
  unfold tick
  split_ifs <;> omega

theorem complementary (a : u + v = D) : tick D j u + tick D j v = 0 := by
  unfold tick
  split_ifs <;> omega

theorem paid (a : u + v = D + 1) :
    tick D j u + tick D j v = (if j = u then 1 else 0) + (if j = v then 1 else 0) := by
  unfold tick
  split_ifs <;> omega

theorem nonneg (a : t ≤ u) : 0 ≤ gain D j t u := sub_nonneg.mpr (monotone a)

theorem bound : gain D j t u ≤ 2 := by
  unfold gain tick
  split_ifs <;> omega

theorem bud (a : t < u) (comp : j + t = D) : 1 ≤ gain D j t u := by
  unfold gain tick
  split_ifs <;> omega

theorem strict (a : t < u) (day : t + u < D) (ord : f < u) :
    gain D u p f < gain D u t u := by
  unfold gain tick
  split_ifs <;> omega

theorem saturated (a : t < u) (day : t + u < D) :
    gain D u p u ≤ gain D u t u := by
  unfold gain tick
  split_ifs <;> omega

theorem last (a : t < u) (day : t + u < D) : 0 < gain D u t u := by
  unfold gain tick
  split_ifs <;> omega

end GMP.Panels.FoldPrice
