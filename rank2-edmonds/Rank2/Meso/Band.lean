import Rank2.Meso.Halve
import Rank2.Meso.Short
import Rank2.Assembly.Polylog

/-! A logarithmic number of target reductions in either intermediate band. The pivot is rebuilt once for every phase. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

variable {d n p m i j k u v l w A B Q G t h b c : ℕ} {ε δ D e α β γ : ℝ}
  {P H : ℕ[X]} {q r : Stage d n p m} {t₁ t₂ : ℝ}

open PivotLocal Forest.Stripe

theorem clock_bound (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ m : ℕ, (depth m+1:ℝ) ≤ D*(width m:ℝ)^(ε/2) := by
  obtain ⟨D,hD,hh⟩ := Assembly.logarithmic (half_pos hε)
  refine ⟨2*D,by positivity,?_⟩
  intro m
  have he : (depth m:ℝ) ≤ D*(width m:ℝ)^(ε/2) := hh _ (by unfold width;omega)
  have hi : (1:ℝ) ≤ depth m := by exact_mod_cast (show 1 ≤ depth m by unfold depth;omega)
  linarith

theorem clock_total (m : ℕ) {D R : ℝ} (hR : 0 < R)
    (hh : (depth m+1:ℝ) ≤ D*(width m:ℝ)^(ε/2)) :
    (depth m+1:ℝ)*(R*(width m:ℝ)^(599/200+ε/2)) ≤ D*R*(width m:ℝ)^(599/200+ε) := by
  have hw : 0 < (width m:ℝ) := by unfold width; positivity
  rw [show 599/200+ε = ε/2+(599/200+ε/2) by ring,Real.rpow_add hw (ε/2)]
  exact (mul_le_mul_of_nonneg_right hh (by positivity :
    (0:ℝ) ≤ R*(width m:ℝ)^(599/200+ε/2))).trans_eq (by ring)

theorem band (hε : 0 < ε) (h : MidPhase (ε/2)) (hb : MiddleBand α β γ)
    (hg : γ ≤ 18/25) (C : ℕ) :
    Stage.Speed (Stage.slack γ C) (Stage.slack α 1) (599/200+ε) := by
  obtain ⟨c,D,P,hD,hq⟩ := h α β γ hb
  obtain ⟨Q,A,G,hsup⟩ := supplies (by norm_num : (0:ℝ) < 1)
  obtain ⟨H,hH⟩ := reset_polynomial G Q P
  obtain ⟨D',hD',hl⟩ := clock_bound hε
  have hf := fee_pos Q hD
  let B := C+2
  have hB : 2 ≤ B := by unfold B;omega
  have hv : (0:ℝ) < B*fee Q D := by unfold B; positivity
  refine ⟨c,D'*(B*fee Q D),peak (3*B) H,mul_pos hD' hv,?_⟩
  intro d n p m hu
  let i := MM.side (width m) α
  let j := MM.side (width m) γ
  have hm : 0 < width m := by unfold width;omega
  have hi : 0 < i := side_pos hm _
  have hi' : i ≤ j := side_mono hm hb.right
  have hj : j ≤ width m := by simpa using side_mono hm (hg.trans (by norm_num : (18:ℝ)/25 ≤ 1))
  let R := B*fee Q D
  let dur := R*(width m:ℝ)^(599/200+ε/2)
  have hs (k : ℕ) (h₁ : i ≤ k) (h₂ : k ≤ j) :
      Bridge d n p m (B*k) k (B*width m) dur H := by
    obtain ⟨q,w,hk,hw⟩ := hq d n p m k hu h₁ h₂
    have hk' : (k:ℝ) ≤ 2*(width m:ℝ)^γ :=
      (Nat.cast_le.mpr h₂).trans (side_hi hm hb.nonneg)
    exact (charged hsup hk hH hu.1 hu.2.1 hk' (by linarith) hw B).weaken
      le_rfl le_rfl (Nat.mul_le_mul_left _ (h₂.trans hj)) le_rfl
  have hc : Stage.slack γ C m ≤ B*j := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have hd : i ≤ Stage.slack α 1 m := by rw [Stage.slack,one_mul];exact le_rfl
  obtain ⟨q,w,hq,hw⟩ := (halve hB hi hi' hj hs).weaken hc hd le_rfl (clock_total m hv (hl m))
  exact ⟨_,_,hq.done le_rfl,hw⟩

theorem middle (hε : 0 < ε) (hs : SmallPhase ε) (hm : MidPhase (ε/2)) :
    Stage.Middle ε := by
  intro C
  exact ((band hε hm high le_rfl C).chain
    (band hε hm medium (by norm_num) 1)).chain (last hε hs)

end Rank2.Meso
