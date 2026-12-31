import Rank2.Complete.Kernel

/-! Numerical and bit bounds for the actual procedures at the
interface of the main and restart compilers. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
namespace Rank2.Device
open OnlineExtension Assembly Extension Compress Polynomial
variable {δ ε : ℝ}

theorem price (k : Kernel) (hδ : 0 < δ) (h : k.Checks δ) :
    ∃ (D : ℝ) (R : ℕ[X]), 0 < D ∧ Rated k.run (δ+δ) D R := by
  obtain ⟨A,T,V,P,Q,G,hA,hT,hV,s⟩ := h
  have hc : 0 < answerC A T V := by unfold answerC;positivity
  obtain ⟨H,hh⟩ := envelope Q
  obtain ⟨R,hR⟩ := heights P Q H k.l G
  obtain ⟨D,hD,hd⟩ := paid_bound hδ hc k.l k.c k.u k.a k.b
  refine ⟨D,R,hD,fun full m => ?_⟩
  obtain ⟨w,t,v,h₁,hw,h₂,ht,h₃,hu⟩ := s m
  exact ⟨_,k.solves full h₁ h₂ hh h₃ (hR m),
    hd full m _ (answer_budget hδ hA hT hV hw ht hu full)⟩

theorem verified (k : Kernel) (hε : 0 < ε) (hl : 0 < k.l) (hk : k.Checks (ε/4)) :
    ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ Works (Complete.engine k) ε D P := by
  have hv := half_pos hε
  rw [show ε/4 = ε/2/2 by ring] at hk
  obtain ⟨A,Q,hA,hq⟩ := price k (half_pos hv) hk
  rw [add_halves] at hq
  obtain ⟨D,P,hD,hw⟩ :=
    OnlineExtension.assemble (T:=OnlineTower.complete) (F:=k.run)
      OnlineTower.complete_ok hq hA hl hv
  rw [add_halves] at hw
  exact ⟨D,P,hD,hw⟩

end Rank2.Device
