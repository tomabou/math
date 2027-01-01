import FastLDMI.Odd.Estimate

/-!
# Intermediate charges per split node
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {A B : Sq K d} {R J : Finset (Fin d)} {z w f t : Fin d → K}
  {a b c : K} {D : Flags d} {i j k : Fin d}
variable {P : Problem K d p} {q : Fin (p+1)} {s : Seed} {bank : Bank}
   {X : Solutions K d p} {g : Fin m → Fin d}

variable {u N : ℕ} {gk : Kernels} {ε S T D₁ C : ℝ}

theorem slice_le (d p : ℕ) : sliceCost d p ≤ 64 * area d p := by
  unfold sliceCost rowsCost loopCost area; nlinarith

theorem shrink_le (m p : ℕ) : shrinkCost m p ≤ 64 * area m p := by
  unfold shrinkCost rowsCost loopCost area; nlinarith

theorem merge_le (d p : ℕ) : loopCost p 8 ≤ 16 * area d p := by
  unfold loopCost area; nlinarith

theorem inflate_le (h : Realizes gk ε S T D₁ C) (K : Type) [Field K]
    (pos : 0 < d) (r : m ≤ d) (f : d ≤ N) (w : N ≤ u^4) (p : ℕ) :
    inflateCost gk.menu K d m p ≤ (64+mapRate C ε N u) * area d p := by
  have a := rectCost h.menu h.positive.le K pos r f w p
  have y : 1+rowsCost m d 6+1+rowsCost p m 5+1+1+loopCost p 7 ≤ 64*area d p := by
    unfold rowsCost loopCost area
    nlinarith
  rw [Nat.add_mul]
  unfold inflateCost
  omega

theorem rebase_le (h : Realizes gk ε S T D₁ C) (K : Type) [Field K]
    (pos : 0 < d) (f : d ≤ N) (w : N ≤ u^4) (p : ℕ) :
    rebaseCost gk.menu K d p ≤ (128+mapRate C ε N u) * area d p := by
  have a := rectCost h.menu h.positive.le K pos le_rfl f w p
  have y : 1+rowsCost p d 10+1+rowsCost p d 10+1+1+rowsCost d d 5+1+
      1+rowsCost p d 12+3 ≤ 128*area d p := by
    unfold rowsCost loopCost area
    nlinarith
  rw [Nat.add_mul]
  unfold rebaseCost mapCost
  omega

theorem back_le (h : Realizes gk ε S T D₁ C) (K : Type) [Field K]
    (pos : 0 < d) (f : d ≤ N) (w : N ≤ u^4) (p : ℕ) :
    backCost gk.menu K d p ≤ (128+mapRate C ε N u) * area d p := by
  have a := rectCost h.menu h.positive.le K pos le_rfl f w p
  have y : 1+rowsCost p d 20+1+1+rowsCost d d 5+1+
      1+loopCost p (1+loopCost d 13+3+2) ≤ 128*area d p := by
    unfold rowsCost loopCost area
    nlinarith
  rw [Nat.add_mul]
  unfold backCost mapCost
  omega

namespace Partition

variable {b : Partition K d p}

omit [Field K] in
theorem first_le (a : b.left.size ≤ d) : b.firstCost ≤ 140*area d p := by
  have e : b.cut.val ≤ p := by omega
  have t := (slice_le d b.cut.val).trans (Nat.mul_le_mul_left _ (area_le le_rfl e))
  have z := (shrink_le b.left.size b.cut.val).trans (Nat.mul_le_mul_left _ (area_le a e))
  have := area_pos d p
  unfold firstCost
  omega

theorem second_le (h : Realizes gk ε S T D₁ C) (pos : 0 < d)
    (a : b.right.size ≤ d) (f : d ≤ N) (w : N ≤ u^4) :
    b.secondCost gk.menu ≤ (300+mapRate C ε N u)*area d p := by
  have e : p-b.cut.val ≤ p := Nat.sub_le ..
  have t := (slice_le d _).trans (Nat.mul_le_mul_left _ (area_le le_rfl e))
  have z := (shrink_le _ _).trans (Nat.mul_le_mul_left _ (area_le a e))
  have y := (rebase_le h K pos f w _).trans (Nat.mul_le_mul_left _ (area_le le_rfl e))
  have := area_pos d p
  unfold secondCost
  rw [Nat.add_mul] at y ⊢
  omega

theorem join_le (h : Realizes gk ε S T D₁ C) (pos : 0 < d)
    (a : b.left.size ≤ d) (c : b.right.size ≤ d) (f : d ≤ N) (w : N ≤ u^4) :
    b.joinCost gk.menu ≤ (400+3*mapRate C ε N u)*area d p := by
  have e : p-b.cut.val ≤ p := Nat.sub_le ..
  have j : b.cut.val ≤ p := by omega
  have t := (slice_le d _).trans (Nat.mul_le_mul_left _ (area_le le_rfl e))
  have x := (inflate_le h K pos a f w _).trans (Nat.mul_le_mul_left _ (area_le le_rfl j))
  have y := (inflate_le h K pos c f w _).trans (Nat.mul_le_mul_left _ (area_le le_rfl e))
  have z := (back_le h K pos f w _).trans (Nat.mul_le_mul_left _ (area_le le_rfl e))
  have := area_pos d p
  have := merge_le d p
  unfold joinCost
  rw [Nat.add_mul] at x y z ⊢
  rw [Nat.mul_assoc 3]
  omega

end Partition
end
end FastLDMI.Odd
