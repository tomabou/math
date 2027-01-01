import FastLDMI.TimeSplit.Queries

/-!
# One common charge for the two query orientations

The factor u may be any positive integer with H ≤ u⁴. The same
charge is valid with n ≤ u⁴ for tall histories.
-/

namespace FastLDMI.TimeSplit

open MM MM.Schur Matrix
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n p m b : ℕ} {d : Bank}
open Finset
variable {s k r H : ℕ} {Z : Zones k p}

variable {ε C : ℝ} {u N : ℕ}

def rate (C ε : ℝ) (N : ℕ) := 16*(fee C ε N + 300)+1000

structure Geometry (H n k u : ℕ) : Prop where
  pos : 0 < n
  small : k ≤ n
  up : 0 < u
  cover : H ≤ u^4 ∨ n ≤ u^4

namespace Geometry
variable (a : Geometry H n k u)
include a

theorem size : side H k ≤ n ∧ side H k ≤ k+1 := by
  obtain ⟨l,h,_,_⟩ := a
  unfold side
  omega

theorem side_le : side H k ≤ u^4 := by
  rcases a.cover with h|h
  · exact max_le (Nat.one_le_pow _ _ a.up) (le_trans (min_le_left ..) h)
  · exact a.size.1.trans h

theorem full (g : Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    {Z : Zones k n} (c : Zones.Convex Z) (b : Zones.Bounded Z H) (p : ℕ) :
    restrictedCost d K (side H k) p Z ≤ rate C ε n * n * (p+k+1) * u := by
  have t := restricted_bound g e K p c b.side (side_pos ..) a.size.1 a.side_le
  have s := a.size
  have f := a.small
  have x : p + side H k + k + 1 ≤ 2 * (p+k+1) := by omega
  have y : k + 2*n + 2*side H k ≤ 5*n := by omega
  calc
    _ ≤ _ := t
    _ ≤ (fee C ε n+300) * (2*(p+k+1)) * (5*n) * u := by gcongr
    _ = 10*(fee C ε n+300) * n * (p+k+1) * u := by ring
    _ ≤ _ := by unfold rate; gcongr; omega

theorem chosen (g : Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    {Z : Zones k n} (c : Zones.Convex Z) (b : Zones.Bounded Z H) (j : Fin p → Fin n)
    (pn : p ≤ n) :
    queriesCost d K H Z j ≤ rate C ε n * n * (p+k+1) * u := by
  have t := restricted_bound g e K n (sample_convex j c) (sample_bounded _ b.side)
    (side_pos ..) a.size.1 a.side_le
  have s := a.size
  have f := a.small
  have l := a.pos
  have x : n + side H k + k + 1 ≤ 4*n := by omega
  have y : k + 2*p + 2*side H k ≤ 3*(p+k+1) := by omega
  have z : restrictedCost d K (side H k) n (sample Z (j ∘ order j)) ≤
      12*(fee C ε n+300)*n*(p+k+1)*u := by
    refine t.trans ?_
    rw [show 12*(fee C ε n+300)*n*(p+k+1)*u =
      (fee C ε n+300)*(4*n)*(3*(p+k+1))*u by ring]
    gcongr
  have base : 6 + (permute j).cost + 1 + loopCost p 4 + 1 +
      loopCost k (loopCost p 6) + 1 + loopCost k (loopCost p 6) + 1 + 1 +
      loopCost n (loopCost p 6) ≤ 1000*n*(p+k+1) := by
    have r := (permute_spec j).2.2
    unfold loopCost
    nlinarith
  have r := Nat.le_mul_of_pos_right (1000*n*(p+k+1)) a.up
  unfold queriesCost
  have r' : 12*(fee C ε n+300)*n*(p+k+1)*u + 1000*n*(p+k+1)*u ≤
      rate C ε n*n*(p+k+1)*u := by
    simp only [rate,Nat.add_mul]
    nlinarith
  omega

end Geometry
end
end FastLDMI.TimeSplit
