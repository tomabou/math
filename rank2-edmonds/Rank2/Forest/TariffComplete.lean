import Rank2.Forest.TariffStill

/-! Absolute exponents for the stationary, single-gap and
intermediate-gap schedules. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Tariffs
open Stripe MM

variable {m n a b d w u H r i j k A L : ℕ} {α β x e ε η C D U c z : ℝ} {s : Bool}


theorem small_bound (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ small ε η := by
  obtain ⟨η,hη,he,hz⟩ := slack hε
  obtain ⟨C,L,hC,h⟩ := schedule hη low
  have hc : 0 < C := by linarith
  refine ⟨η,hη,he,fun A => ?_⟩
  obtain ⟨D,hD,hA⟩ := mild hη A
  refine ⟨L,8*D*C,by positivity,fun m => ?_⟩
  have ht : side (width m) 0 = 1 := by simp [side]
  obtain ⟨w,u,r,hw,p⟩ := h m 1 ht.le ht.ge
  have hd := p.phase hz hD hA
  rw [Nat.cast_one,mul_one] at hd
  exact ⟨_,_,_,_,_,_,hw,le_rfl,hd,p.still hη hz hD hA⟩

theorem medium_bound (hε : 0 < ε) (hb : MiddleBand α β x) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ medium α β x ε η := by
  obtain ⟨η,hη,he,hz⟩ := slack hε
  obtain ⟨C,L,hC,h⟩ := schedule hη (mid hb)
  have hc : 0 < C := by linarith
  refine ⟨η,hη,he,fun A => ?_⟩
  obtain ⟨D,hD,hA⟩ := mild hη A
  refine ⟨L,8*D*C,by positivity,fun m a ha hu => ?_⟩
  obtain ⟨w,u,r,hw,p⟩ := h m a ha hu
  exact ⟨_,_,_,_,_,_,hw,le_rfl,p.phase hz hD hA⟩

end Rank2.Forest.Tariffs

