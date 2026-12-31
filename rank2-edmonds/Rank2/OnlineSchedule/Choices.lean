import Rank2.OnlineSchedule.Raised

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSchedule
open Online Online.Ordinal
open Forest Forest.Stripe MM OnlineRect OAI.LinearAlgebra.MatrixExponent
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {α β x y e ε η : ℝ} {s : Bool} {u r p i j l : ℕ}
    {q z : UniformMM.Config}

def BothShapes (β x e η : ℝ) :=
  ∃ (q z v : UniformMM.Config) (B D : ℕ),
    Strong q z β x (e-1+η) B ∧
    (∃ q', Strong q' v 1 β (e-1-x+β+η) D)

theorem shapes (h : Stripe.Band β x e) (he : 0 < η)
    (hx : x ≤ y) (hy : 1/10 ≤ y) (hb : 1/10 ≤ β)
    (h₁ : Rectangle.U y 1 β < e-1+η) (h₂ : Rectangle.U 1 β y < e-1+η)
    (h₃ : Rectangle.U β 1 1 < e-1-x+β+η)
    (h₄ : Rectangle.U 1 1 β < e-1-x+β+η) :
    BothShapes β x e η := by
  obtain ⟨q,z,B,_,hw⟩ := strong (h.cycle η he) h.nonneg hx hy hb h₁ h₂
  obtain ⟨u,v,D,_,hv⟩ := strong (h.epoch η he) (by linarith) le_rfl hb (by norm_num) h₃ h₄
  exact ⟨q,z,v,B,D,hw,u,hv⟩

theorem low (he : 0 < η) : BothShapes (1/2) 0 (5/2) η := by
  apply shapes (y:=1/10) Stripe.small he <;>
    norm_num [Rectangle.U,Rectangle.benchmark] <;> linarith

theorem middle (he : 0 < η) : BothShapes (41/50) (17/25) (599/200) η := by
  apply shapes (y:=17/25) Stripe.medium.toBand he <;>
    norm_num [Rectangle.U,Rectangle.benchmark] <;> linarith

theorem high (he : 0 < η) : BothShapes (91/100) (18/25) (599/200) η := by
  apply shapes (y:=18/25) Stripe.high.toBand he <;>
    norm_num [Rectangle.U,Rectangle.benchmark] <;> linarith

end Rank2.OnlineSchedule

