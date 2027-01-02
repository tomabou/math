import NR53.KeaPayment

/-! The row rate includes all remaining upper levels and one terminal allowance. It does not depend on a prospective output. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Upper
open Finset Substitute Substitute.Pool Branch NR53.Recovery.Labels
variable {m D m' D' n N : ℕ} {s B : ℝ}

def rate (s : ℝ) (N : ℕ) (B : ℝ) (D : ℕ) :=
  (N:ℝ)*((unitFee s+8)*logFactor (640*N)*D+B)

def allowance (s : ℝ) (N : ℕ) (B : ℝ) (D m u : ℕ) :=
  (m:ℝ)*rate s N B D + stake s N u

def transfer (s : ℝ) (N : ℕ) (B : ℝ) (D w : ℕ) :=
  (N:ℝ) + w*rate s N B (D-1)

theorem rate_nn (a : 2 < s) (b : 0 ≤ B) (N D : ℕ) :
    0 ≤ rate s N B D := by
  have u := unitFee_nn a
  unfold rate
  positivity

theorem rate_mono (a : 2 < s) (N : ℕ) (B : ℝ) (t : D' ≤ D) :
    rate s N B D' ≤ rate s N B D := by
  have u := unitFee_nn a
  unfold rate
  gcongr

theorem transfer_nn (a : 2 < s) (b : 0 ≤ B) (N D w : ℕ) :
    0 ≤ transfer s N B D w :=
  add_nonneg (by positivity) (mul_nonneg (by positivity) (rate_nn a b N _))

theorem cover_child (a : 2 < s) (b : 0 ≤ B) (t : D' < D) (h : m' ≤ m) :
    allowance s N B D' m' 0 ≤ transfer s N B D m := by
  rw [allowance,stake,excess_zero (by linarith : 1 ≤ s-1),mul_zero,add_zero]
  exact (mul_le_mul (Nat.cast_le.mpr h) (rate_mono a N B (Nat.le_sub_one_of_lt t))
    (rate_nn a b N D') (by positivity)).trans (le_add_of_nonneg_left (by positivity))

/-! Recursion reduces the remaining depth. Base row charges and the one-time charge for a broad root telescope separately. -/
theorem decrement (s : ℝ) (N : ℕ) (B : ℝ) (m u : ℕ) (d : 0 < D) :
    unitFee s * amount (s-1) m N u +
      (8*((m:ℝ)*N) + m*rate s N B (D-1)) ≤ allowance s N B D m u := by
  have a : 8*((m:ℝ)*N) ≤ 8*area m N := mul_le_mul_of_nonneg_left (cells ..) (by norm_num)
  apply (add_le_add_right (add_le_add_left a _) _).trans
  unfold allowance amount stake rate area
  rw [Nat.cast_sub d,Nat.cast_one]
  exact le_of_eq (by ring)

/-! Sum both orientations of all slot fees. The fixed charge covers direct leaves and the row weights of allocated children need only add to at most their parent. -/
theorem allocation {l r : ℕ} {p : Fin l → ℕ} {q : Fin r → ℕ}
    (a : 2 < s) (b : 0 ≤ B) (N : ℕ) (d : 0 < D) (u : ℕ)
    (g : l+r ≤ 8*m) (h : (∑ i, p i) + ∑ j, q j ≤ m) :
    unitFee s * amount (s-1) m N u +
      ((∑ i, transfer s N B D (p i)) + ∑ j, transfer s N B D (q j)) ≤
        allowance s N B D m u := by
  apply le_trans _ (decrement s N B m u d)
  apply add_le_add_right
  have y : (∑ i, (p i:ℝ)) + (∑ j, (q j:ℝ)) ≤ m := by exact_mod_cast h
  have z : (l:ℝ)+r ≤ 8*(m:ℝ) := by exact_mod_cast g
  simp only [transfer,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← sum_mul]
  have r₁ := mul_le_mul_of_nonneg_right y (rate_nn a b N (D-1))
  have r₂ := mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℝ) N)
  linarith only [r₁,r₂]

end NR53.Recovery.Upper
