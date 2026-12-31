import Rank2.Resize.Run

/-! Separate the cost of both reductions from that of the single
square problem. No hidden dependence on a dimension enters the constant. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Resize
open UniformMM RightBasis
variable {n p m C : ℕ} {B : Config} {D E s : ℝ}

def front (s : ℝ) (n p m : ℕ) :=
  (extent n p m:ℝ)^s + (width m:ℝ) * (width (size n p m):ℝ)^(s-1)

def factor (D E s : ℝ) := E + 200 + 2*scale D s

theorem Valid.factor_pos (hv : Valid B C D E s) : 0 < factor D E s := by
  have := scale_pos hv.pos s
  have := hv.pos'
  unfold factor
  positivity

theorem parallel_bound (hD : 0 < D) (s : ℝ) (n p m : ℕ) :
    (charge D s m (size n p m):ℝ) ≤
    2*scale D s * ((width m:ℝ) * (width (size n p m):ℝ)^(s-1)) := by
  let d := size n p m
  have hd : d ≤ m := size_le ..
  have hk : ((m+(d+1):ℕ):ℝ) ≤ 2*(width m:ℝ) := by
    exact_mod_cast (show m+(d+1) ≤ 2*width m by unfold width;omega)
  have h := scale_pos hD s
  apply (Nat.floor_le (show 0 ≤ scale D s * ((m+(d+1):ℕ):ℝ) * ((d+1:ℕ):ℝ)^(s-1)
    by positivity)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk h.le) (by positivity)).trans
  rw [show d+1 = width (size n p m) by unfold d width;omega]
  exact le_of_eq (by ring)

theorem extent_power (hs : 1 ≤ s) (n p m : ℕ) :
    (extent n p m:ℝ) ≤ (extent n p m:ℝ)^s := by
  have ht : (1:ℝ) ≤ extent n p m := by
    exact_mod_cast (show 1 ≤ extent n p m by unfold extent;omega)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht hs


theorem Valid.fee_le (hv : Valid B C D E s) (n p m : ℕ) :
    (fee D E s n p m:ℝ) ≤ factor D E s * front s n p m := by
  let d := size n p m
  let N := extent n p m
  let M := (width m:ℝ) * (width d:ℝ)^(s-1)
  have hd : d ≤ m := size_le ..
  have hf : fee D E s n p m =
      ⌊E*(extent n p d:ℝ)^s⌋₊ + (20+17+extra n p m d) + charge D s m d := by
    dsimp only [d,fee,overhead]
    omega
  have hE := hv.pos'
  have hs := hv.two
  have ht : (extent n p d:ℝ)^s ≤ (N:ℝ)^s :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast
      (Nat.add_le_add_left hd (1+n+p))) (by linarith)
  have h₁ := (Nat.floor_le (show 0 ≤ E*(extent n p d:ℝ)^s by positivity)).trans
    (mul_le_mul_of_nonneg_left ht hE.le)
  have h₂ : ((20+17+extra n p m d:ℕ):ℝ) ≤ 200*(N:ℝ)^s := by
    have h : ((20+17+extra n p m d:ℕ):ℝ) ≤ 200*(N:ℝ) := by
      exact_mod_cast (show 20+17+extra n p m d ≤ 200*N by
        unfold N extent extra packCost;omega)
    exact h.trans (mul_le_mul_of_nonneg_left (extent_power (by linarith : 1 ≤ s) n p m)
      (by norm_num))
  rw [hf,Nat.cast_add,Nat.cast_add]
  apply (add_le_add (add_le_add h₁ h₂) (parallel_bound hv.pos s n p m)).trans
  have h₃ : 0 ≤ 2*scale D s * (N:ℝ)^s := by have := scale_pos hv.pos s;positivity
  have h₄ : 0 ≤ (E+200) * M := by unfold M;positivity
  change E*(N:ℝ)^s + 200*(N:ℝ)^s + 2*scale D s*M ≤ factor D E s * ((N:ℝ)^s+M)
  unfold factor
  linarith only [h₃,h₄]

end Rank2.Resize

