import FastLDMI.TimeSplit.TileCost

/-!
# A separate payment for each interval

No reordering of dependent multiplications is required. The same
execution admits both the thin payment per general update and the
uniform fourth-root bound for large blocks.
-/

namespace FastLDMI.TimeSplit

open MM MM.Schur Matrix
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n p m b : ℕ} {d : Bank}

variable {ε C : ℝ} {M u N z : ℕ}

def fee (C ε : ℝ) (N : ℕ) := 100 + 2*factor C ε N

theorem block_estimate (h : b ≤ N) (t : n ≤ N) : blocks n b * b ≤ 2*N := by
  rw [blocks,Nat.add_mul,Nat.one_mul]
  have := Nat.div_mul_le_self n b
  omega

theorem width_le (pos : 0 < N) (mle : m ≤ N) (ple : p ≤ N) : width m p ≤ N :=
  max_le pos (max_le mle ple)

theorem estimate_with {cap : ℕ} (K : Type) [Field K] (t : n ≤ N) (h : width m p ≤ N)
    (v : width m p ≤ z)
    (cost : d.time K (width m p) (width m p) p m ≤ factor C ε cap * width m p * z) :
    time d K n m p ≤ fee C ε cap * N * z := by
  let b := width m p
  have pos : 0 < b := width_pos _ _
  have m₁ : m ≤ b := le_trans (le_max_left ..) (le_max_right ..)
  have b₁ : 1 ≤ b*z := Nat.one_le_iff_ne_zero.mpr (by
    have hz : 0 < z := pos.trans_le v
    positivity)
  have b₂ : b ≤ b*z := Nat.le_mul_of_pos_right _ (pos.trans_le v)
  have b₃ : b*m ≤ b*z := Nat.mul_le_mul_left _ (m₁.trans v)
  have pay : oneTime d K b m p + 3 ≤ (31 + factor C ε cap) * b * z := by
    change d.time K b b p m ≤ factor C ε cap * b * z at cost
    simp only [oneTime,cutTime,loopCost]
    nlinarith
  have chunk := Nat.mul_le_mul_left (blocks n b) pay
  have r := Nat.mul_le_mul_right ((31 + factor C ε cap)*z) (block_estimate h t)
  have nz : N ≤ N*z := Nat.le_mul_of_pos_right _ (pos.trans_le v)
  have np : 0 < N := pos.trans_le h
  change 8 + (3 + blocks n b * (oneTime d K b m p + 3)) + 1 + (3 + n*(6+3)) ≤ _
  unfold fee
  nlinarith

theorem estimate (K : Type) [Field K] (t : n ≤ N) (h : width m p ≤ N)
    (v : width m p ≤ z)
    (cost : d.time K (width m p) (width m p) p m ≤ factor C ε N * width m p * z) :
    time d K n m p ≤ fee C ε N * N * z :=
  estimate_with K t h v cost

theorem thin (g : Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    (pos : 0 < N) (t : n ≤ N) (s : m ≤ N) (r : p ≤ N) (cover : N ≤ M^2) :
    time d K n m p ≤ fee C ε N * N * (p+1+2*M*m) := by
  have h := width_le pos s r
  have f : m ≤ width m p := le_trans (le_max_left ..) (le_max_right ..)
  have k : p ≤ width m p := le_trans (le_max_right ..) (le_max_right ..)
  have u : 0 < M := by by_contra! b; simp [show M = 0 by omega] at cover; omega
  have a : m ≤ M*m := Nat.le_mul_of_pos_left _ u
  have z : width m p + M*m ≤ p+1+2*M*m := by rw [Nat.mul_assoc]; unfold width; omega
  have bound : Bank.roof (width m p) m ε ≤
      (width m p:ℝ)^ε * width m p * ((width m p + M*m : ℕ):ℝ) := by
    push_cast
    exact roof_thin (width_pos ..) (h.trans cover) _ _
  exact (estimate K t h (Nat.le_add_right _ _)
    (tile_cost g e (width_pos ..) h f k K bound)).trans (Nat.mul_le_mul_left _ z)

theorem wide (g : Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    (pos : 0 < N) (t : n ≤ N) (s : m ≤ N) (r : p ≤ N) (cover : N ≤ u^4) :
    time d K n m p ≤ fee C ε N * N * ((p+m+1)*u) := by
  have h := width_le pos s r
  have f : m ≤ width m p := le_trans (le_max_left ..) (le_max_right ..)
  have k : p ≤ width m p := le_trans (le_max_right ..) (le_max_right ..)
  have pu : 0 < u := by by_contra! b; simp [show u = 0 by omega] at cover; omega
  have z : width m p * u ≤ (p+m+1)*u := Nat.mul_le_mul_right _ (by unfold width; omega)
  have bound : Bank.roof (width m p) m ε ≤
      (width m p:ℝ)^ε * width m p * ((width m p * u : ℕ):ℝ) := by
    push_cast
    exact roof_wide (width_pos ..) (h.trans cover) f _
  exact (estimate K t h (Nat.le_mul_of_pos_right _ pu)
    (tile_cost g e (width_pos ..) h f k K bound)).trans (Nat.mul_le_mul_left _ z)

end
end FastLDMI.TimeSplit
