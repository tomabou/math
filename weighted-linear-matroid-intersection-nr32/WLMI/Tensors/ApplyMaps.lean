import WLMI.Tensors.WireGrowth
import WLMI.Tensors.Tradeoff

/-! # Choosing the scale of a matrix product and padding the two dimensions -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]
open scoped Classical
variable {I J M L : Type}
open Matrix
variable {a b c e : ℕ}

variable {p q x y z r i j k s : ℕ}

namespace Tile
variable {w N : ℕ}

def height (c d w : ℕ) := Nat.clog (2^(c*d)) w
def pad (a d N : ℕ) := 2^((a+1)*d*(N+1))

theorem base (hc : 1 ≤ c) (hd : 1 ≤ d) : 2 ≤ 2^(c*d) :=
  le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) (Nat.mul_pos hc hd))

theorem enough (hc : 1 ≤ c) (hd : 1 ≤ d) (w N : ℕ) :
    w ≤ (2^(c*(N+height c d w)))^d := by
  apply (Nat.le_pow_clog (base hc hd) w).trans
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold height
  rw [mul_right_comm c d]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left ..))

theorem short (hc : 1 ≤ c) (hd : 1 ≤ d) (hw : w ≤ 2^j) : height c d w ≤ j :=
  (Nat.clog_le_iff_le_pow (base hc hd)).mpr (hw.trans (Nat.pow_le_pow_left (base hc hd) _))

theorem scale' (hc : 1 ≤ c) (hd : 1 ≤ d) (hw : 1 < w)
    (hs : 1 ≤ s) (hx : w^r ≤ x^s) (h : s*(a+1) ≤ r*c) :
    2^((a+1)*d*(height c d w).pred) ≤ x := by
  apply (Nat.pow_le_pow_iff_left (by omega : s ≠ 0)).mp
  apply le_trans _ hx
  apply le_trans _ (Nat.pow_le_pow_left (Nat.pow_pred_clog_lt_self (base hc hd) hw).le r)
  rw [← pow_mul,← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = s*(a+1)*d*(height c d w).pred := by ring
    _ ≤ r*c*d*(height c d w).pred := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    _ = _ := by unfold height; ring

theorem scale (hc : 1 ≤ c) (hd : 1 ≤ d) (hw : 1 ≤ w) (h : s*(a+1) ≤ r*c)
    (hs : 1 ≤ s) (hx : w^r ≤ x^s) (N : ℕ) :
    2^((a+1)*d*(N+height c d w)) ≤ pad a d N * x := by
  by_cases e : 1 < w
  · have hn : 0 < height c d w := Nat.clog_pos (base hc hd) e
    apply le_trans _ (Nat.mul_le_mul_left (pad a d N) (scale' hc hd e hs hx h))
    unfold pad
    rw [← pow_add,← mul_add,show N+1+(height c d w).pred=N+height c d w by rw [Nat.pred_eq_sub_one]; omega]
  · have xp : 1 ≤ x := by
      by_contra! hg
      rw [show x=0 by omega,zero_pow (by omega : s ≠ 0)] at hx
      exact (Nat.pow_pos hw).not_ge hx
    apply le_trans _ (Nat.le_mul_of_pos_right _ xp)
    apply Nat.pow_le_pow_right (by decide)
    rw [height,Nat.clog_of_right_le_one (by omega : w ≤ 1)]
    exact Nat.mul_le_mul_left _ (by omega)

end Tile
end WLMI.Weave
end

/-! # Numbering the cells of a rectangle -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]
open scoped Classical
variable {I J M L : Type}
open Matrix
variable {a b c e : ℕ}

variable {p q x y z r i j k s : ℕ}

variable {w : ℕ}

abbrev Coord (m n : ℕ) := Fin m × Fin n

end WLMI.Weave
end

/-! # Entrywise interpretation of a tensor formula -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}
variable {F : Type*} [CommRing F]
open scoped Classical
variable {I J M L : Type}
open Matrix
variable {a b c e : ℕ}

variable {p q x y z r i j k s : ℕ}

variable {w : ℕ}

theorem distribute [Fintype I] [Fintype J] [Fintype M]
    (x : I → F) (y : J → F)
    (a : M → I → F) (b : M → J → F) (c : M → F) :
    (∑ p, c p * ((∑ i, a p i*x i)*(∑ j, b p j*y j))) =
     ∑ i, ∑ j, (∑ p, a p i*b p j*c p) * x i * y j := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro p _
  ring

theorem dense (x : Coord m n → F) (y : Coord n w → F) (i : Fin m) (k : Fin w) :
    (∑ u : Coord m n, ∑ v : Coord n w, delta u.2 v.1 * delta (u.1,v.2) (i,k) *
        x u * y v) = ∑ j, x (i,j)*y (j,k) := by
  simp only [Coord,Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · apply sum_congr rfl
    intro j _
    rw [sum_eq_single j]
    · rw [sum_eq_single k]
      · simp
      · intro t _ ht; simp [delta_pair,delta_ne ht]
      · simp
    · intro t _ ht; simp [delta_ne (Ne.symm ht)]
    · simp
  · intro t _ ht; simp [delta_pair,delta_ne ht]
  · simp

end WLMI.Weave
end
