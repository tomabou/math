import FastLDMI.Sweep.Cross

/-!
# A common unit for ordinary and exceptional reads

With n ≤ M² only the exceptional updates are paid at the M rate.
For the second bound take n ≤ u⁴ and M = 0. Both estimates concern
one execution with the same product selection.
-/

namespace FastLDMI.Sweep

open MM MM.Schur Matrix Finset TimeSplit
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}

structure Regime (d : Bank) (ε C : ℝ) (H n u M : ℕ) : Prop where
  bank : Bank.Performance d ε C
  ep : 0 ≤ ε
  positive : 0 < n
  up : 0 < u
  ordinary : H ≤ u^4 ∨ n ≤ u^4
  general : n ≤ M^2 ∨ n ≤ u^4

def unit (C ε : ℝ) (n : ℕ) := 16 * (rate C ε n + 1000)

def load (u M k p r : ℕ) := (p+k+1)*u + M*r

namespace Regime
variable (z : Regime d ε C H n u M)
include z

theorem load_base (k p r : ℕ) : p+k+1 ≤ load u M k p r :=
  (Nat.le_mul_of_pos_right _ z.up).trans (Nat.le_add_right ..)

theorem dense_inner (K : Type) [Field K] (hk : k ≤ n) (hp : p ≤ n) (hr : r ≤ k) :
    TimeSplit.time d K n r p ≤ 2*rate C ε n*n*load u M k p r := by
  have e := z.load_base k p r
  have f : fee C ε n ≤ rate C ε n := by unfold rate; omega
  rcases z.general with a|a
  · have t := thin z.bank z.ep K z.positive le_rfl (hr.trans hk) hp a
    have h : p+1+2*M*r ≤ 2*load u M k p r := by
      have := Nat.le_mul_of_pos_right (p+k+1) z.up
      unfold load; nlinarith
    calc
      _ ≤ _ := t
      _ ≤ rate C ε n*n*(2*load u M k p r) := by gcongr
      _ = _ := by ring
  · have t := wide z.bank z.ep K z.positive le_rfl (hr.trans hk) hp a
    have h : (p+r+1)*u ≤ load u M k p r := by
      refine le_trans ?_ (Nat.le_add_right _ _)
      exact Nat.mul_le_mul_right _ (by omega)
    exact t.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) h)

theorem sparse_products (K : Type) [Field K] (hk : k ≤ n) (hp : p ≤ n)
    {Z : Zones k n} (c : Zones.Convex Z) (b : Zones.Bounded Z H)
    (q : Fin p → Fin n) (r : ℕ) :
    restrictedCost d K (side H k) p Z + queriesCost d K H Z q ≤
      2*rate C ε n*n*load u M k p r := by
  have geo : Geometry H n k u := ⟨z.positive,hk,z.up,z.ordinary⟩
  have x := geo.full z.bank z.ep K c b p
  have y := geo.chosen z.bank z.ep K c b q hp
  have h : rate C ε n*n*(p+k+1)*u ≤ rate C ε n*n*load u M k p r := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  nlinarith

end Regime

theorem overhead (hn : 0 < n) (hk : k ≤ n) (hp : p ≤ n) (hr : r ≤ k) :
    6 + (20*(k+1) + 5*r^2) +
      (9 + rowCost k n 10 + rowCost p k 7 + rowCost n k 7) +
      2*(3 + rowCost n r 7 + rowCost r p 9) + rowCost p n 23 ≤
    1000*n*(p+k+1) := by
  have a : r*p ≤ k*n := Nat.mul_le_mul hr hp
  have b : r*r ≤ k*n := Nat.mul_le_mul hr (hr.trans hk)
  have e : n*r ≤ n*k := Nat.mul_le_mul_left _ hr
  have c : p*k ≤ p*n := Nat.mul_le_mul_left _ hk
  unfold rowCost loopCost
  nlinarith

theorem cross_cost (z : Regime d ε C H n u M) {S : Scheme K k n} (a : S.Good H)
    (hk : k ≤ n) (hp : p ≤ n) (q : Fin p → Fin n) :
    crossCost d H S q ≤ unit C ε n * n * load u M k p S.exceptions := by
  have b := z.sparse_products K hk hp a.intervals a.height q S.exceptions
  have e := z.dense_inner K hk hp S.count_le
  have y := overhead z.positive hk hp S.count_le
  have t := compact_bound S.broad
  change _ ≤ 20*(k+1) + 5*S.exceptions^2 at t
  have w := Nat.mul_le_mul_left (1000*n) (z.load_base k p S.exceptions)
  have cap : 1000*n*load u M k p S.exceptions +
      3*(2*rate C ε n*n*load u M k p S.exceptions) ≤
      unit C ε n*n*load u M k p S.exceptions := by
    unfold unit; nlinarith
  unfold crossCost sparseCost denseCost
  omega

end
end FastLDMI.Sweep
