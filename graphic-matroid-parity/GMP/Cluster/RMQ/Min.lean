import GMP.Cluster.Order.Invert

/-!
# Range-minimum certificates on half-open intervals

Positions are one-based, and permutations have null position zero.
Both adjacent and overlapping blocks use the same minimum operator.
-/

namespace GMP.Cluster.RMQ

open GMP.Cost GMP.Cluster.Order

structure Minimum (K : ℕ) (g w : ℕ → ℕ) (x y : ℕ) (v : Interval) : Prop where
  valid : Valid K v.2
  score : v.1 = w v.2
  low : x ≤ g v.2
  high : g v.2 < y
  least : ∀ i, Valid K i → x ≤ g i → g i < y → w v.2 ≤ w i

variable {K x y z t i : ℕ} {g w : ℕ → ℕ} {a b : Interval}

theorem Minimum.one (h : Permutes K g) (hi : Valid K i) (eq : g i = x) :
    Minimum K g w x (x+1) (w i,i) := by
  refine ⟨hi,rfl,eq.ge,eq.trans_lt (Nat.lt_succ_self _),?_⟩
  intro j hj lo ht
  exact (congrArg w (h.injective hi hj (by omega))).le

theorem Minimum.combine (u : Minimum K g w x y a) (v : Minimum K g w z t b)
    (xz : x ≤ z) (zy : z ≤ y) (yt : y ≤ t) :
    Minimum K g w x t (best a b).1 := by
  have first := u.score
  have second := v.score
  by_cases h : a.1 ≤ b.1
  · have use : (best a b).1 = a := by simp [best,branch,Cost.le,h,ret]
    rw [use]
    refine ⟨u.valid,u.score,u.low,u.high.trans_le yt,?_⟩
    intro i hi lo lt
    rcases lt_or_ge (g i) y with l|r
    · exact u.least _ hi lo l
    exact ((first.symm.trans_le h).trans_eq second).trans (v.least _ hi (zy.trans r) lt)
  have use : (best a b).1 = b := by simp [best,branch,Cost.le,h,ret]
  rw [use]
  refine ⟨v.valid,v.score,xz.trans v.low,v.high,?_⟩
  intro i hi lo lt
  rcases lt_or_ge (g i) y with l|r
  · exact ((second.symm.trans_le (le_of_not_ge h)).trans_eq first).trans (u.least _ hi lo l)
  exact v.least _ hi (zy.trans r) lt

end GMP.Cluster.RMQ
