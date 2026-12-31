import Rank2.OnlineSchedule.Boost

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSchedule
open Online Online.Ordinal
open Forest Forest.Stripe MM OnlineRect OAI.LinearAlgebra.MatrixExponent
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {α β x y e ε η : ℝ} {s : Bool} {u r p i j l : ℕ}
    {q z : UniformMM.Config}

noncomputable def allowance (c : ℕ) (e : ℝ) := c*boost+⌈3*((c:ℝ)*(boost:ℝ)^e)⌉₊

theorem paid [Fintype I] [Fintype J] [Fintype T] {L D : ℕ} {f : Product I J T} (hn : 0 < n)
    (hw : (w:ℝ) ≤ D*(n:ℝ)^e) (hd : 99*D+allowance c e ≤ L)
    (hv : ∃ u, Valid f u (c*(boost*n)) ∧
      (u:ℝ) ≤ 3*((c:ℝ)*((boost*n:ℕ):ℝ)^e)+9*area i j l)
    (ha : area i j l ≤ 11*w) :
    Valid f ⌊L*(n:ℝ)^e⌋₊ (L*n) := by
  obtain ⟨u,hu,h⟩ := hv
  refine hu.weaken (Nat.le_floor ?_) ?_
  · have hl : 99*(D:ℝ)+3*(c*(boost:ℝ)^e) ≤ L := by
      apply le_trans _ (Nat.cast_le.mpr hd)
      unfold allowance
      push_cast
      have hc := Nat.le_ceil (3*((c:ℝ)*(boost:ℝ)^e))
      linarith [show (0:ℝ) ≤ (c:ℝ)*boost by positivity]
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)] at h
    have ht : (area i j l:ℝ) ≤ 11*w := by exact_mod_cast ha
    apply le_trans _ (mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ (n:ℝ)^e))
    linarith
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by unfold allowance at hd;omega)

theorem strong (hg : Growth β x e) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : 1/10 ≤ y) (hb : 1/10 ≤ β)
    (hu : Rectangle.U y 1 β < e) (hv : Rectangle.U 1 β y < e) :
    ∃ q z L, 0 < L ∧ Strong q z β x e L := by
  obtain ⟨D,hD,h₀⟩ := scaled hg (by decide : 0 < 8)
  obtain ⟨u,A,_,h₁⟩ := UniformMM.fast (by linarith) (by norm_num) (by linarith) hu
  obtain ⟨v,B,_,h₂⟩ := UniformMM.fast (by norm_num) (by linarith) (by linarith) hv
  let L := 99*D+allowance A e+allowance B e
  have hd : D ≤ L := by unfold L;omega
  refine ⟨u,v,L,hD.trans_le hd,?_⟩
  intro n hn
  obtain ⟨w,hw,he⟩ := h₀ n hn
  have h := larger hw (Nat.le_floor (he.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity))))
    (Nat.mul_le_mul_right n hd)
  have hp : 0 < boost*n := Nat.mul_pos (by decide) hn
  have hm : 8*n ≤ side (boost*n) 1 := by
    simpa only [side_one] using boosted hn (by norm_num : (0:ℝ) ≤ 1) le_rfl (by norm_num)
  have hβ := boosted hn (by linarith) le_rfl hb
  have hδ : Fintype.card (Fin (8*side n x)) ≤ side (boost*n) y := by
    simpa using boosted hn hx hxy hy
  refine ⟨_,h,⟨rfl,h.toBudget,?_⟩,⟨rfl,h.toBudget,?_⟩,Nat.floor_le (by positivity)⟩
  · intro J T _ _ _ _ hj ht
    exact paid (L:=L) (c:=A) hn he (by unfold L;omega)
      (product_bound h₁ hp hδ (hj.trans hm) (ht.trans hβ))
      (count_ops hw.toBudget.roll (by simp) hj ht)
  · intro I J _ _ _ _ hi hj
    exact paid (L:=L) (c:=B) hn he (by unfold L;omega)
      (product_bound h₂ hp (hi.trans hm) (hj.trans hβ) hδ)
      (count_ops hw.toBudget hi hj (by simp))

end Rank2.OnlineSchedule

