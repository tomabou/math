import Rank2.OnlineFast.Avoid
import Rank2.OnlineFast.Radix

/-! Avoidance in quasilinear time, independently of unused alphabet
capacity. The multiplier 2*k controls the supply of interpolation nodes. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Fast Polynomial
variable {k : ℕ} {ε : ℝ}

def Avoidance (k c : ℕ) (ε D : ℝ) (P : ℕ[X]) :=
  ∀ d n : ℕ, (2*k+allowance c)*width n ≤ d → ∃ w,
    Avoids (avoidRows k d n c) w P ∧ (w:ℝ) ≤ D*(width n:ℝ)^(1+ε)

theorem avoidance (c : ℕ) (h : Radix k ε) :
    ∃ D P, 0 < D ∧ Avoidance k c ε D P := by
  obtain ⟨D,P,hD,hf⟩ := h.conv
  obtain ⟨V,Q,hV,he⟩ := h.eval
  have hs : 1 < 1+ε := by linarith [h.pos]
  obtain ⟨U,hU,hu⟩ := growth hs hD (Nat.succ_pos c)
  obtain ⟨R,hR⟩ := avoid_bits P Q c
  refine ⟨avoidC c U V (1+ε),R,by unfold avoidC; positivity,?_⟩
  intro d n hd
  have hi : 0 < width n := by unfold width; omega
  have hlo := (Nat.le_mul_of_pos_right _ hi).trans hd
  have hal : allowance c*width n ≤ d :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left ..)).trans hd
  have hkd : 2*k ≤ d := by omega
  have hm := dyad (width n)
  have hN := dyad ((c+1)*wide n)
  have hhm := wide_bound n
  have hhN := tall_bound c n
  have hNd := hhN.trans hal
  have hn : n ≤ wide n := (by unfold width; omega : n ≤ width n).trans (ceiling_bound _)
  obtain ⟨w,hp,hw⟩ := hu hf hkd _ hm
  obtain ⟨v,hev,hv⟩ := he d _ hkd hN
  rw [avoidRows,dite_eq_left hal]
  exact ⟨_,avoid_ok hm hN.pos hNd (ceiling_bound _) hn hp hev (hR n _ _ hhm hhN),
    avoid_work hs.le hU hV hhm hhN hw hv⟩

end Rank2.OnlineFast
