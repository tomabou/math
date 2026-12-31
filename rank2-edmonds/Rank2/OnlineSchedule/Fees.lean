import Rank2.OnlineSchedule.Place

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSchedule
open Online Online.Ordinal
open Forest Forest.Epoch OnlineDelay MM
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


open Tariffs

variable {α β x η ε : ℝ}

def Short (ε η : ℝ) :=
  ∀ A : ℕ, ∃ (h : Hardware) (L : ℕ) (D : ℝ), 0 < D ∧
    ∀ m n p, n ≤ 4*width m → p ≤ 4*width m →
    ∃ j : Design m n p, Placed h true (1/2) 0 1 L j ∧
      (Tariffs.phase A η m j.rate:ℝ) ≤ D*(width m:ℝ)^(5/2+ε) ∧
      ∀ Δ : ℕ, (Tariffs.still A η m j.block j.rate Δ:ℝ) ≤
        D*((width m:ℝ)^(9/4+ε)+(width m:ℝ)^(3/2+ε)*Δ)

def Range (α β x ε η : ℝ) :=
  ∀ A : ℕ, ∃ (h : Hardware) (L : ℕ) (D : ℝ), 0 < D ∧
    ∀ m n p a, n ≤ 4*width m → p ≤ 4*width m →
    side (width m) α ≤ a → a ≤ side (width m) x →
    ∃ j : Design m n p, Placed h false β x a L j ∧
      (Tariffs.phase A η m j.rate:ℝ)*a ≤ D*(width m:ℝ)^(599/200+ε)

theorem short (he : 0 < η) (hz : 10*η ≤ ε) : Short ε η := by
  obtain ⟨q,C,L,hC,h⟩ := schedule he Tariffs.low (low he)
  have hc : 0 < C := by linarith
  intro A
  obtain ⟨D,hD,hA⟩ := mild he A
  refine ⟨q,L,8*D*C,by positivity,fun m n p hn hp => ?_⟩
  have ht : side (width m) 0 = 1 := by simp [side]
  obtain ⟨w,u,r,hw,y,v⟩ := h m 1 ht.le ht.ge
  have hd := y.phase hz hD hA
  rw [Nat.cast_one,mul_one] at hd
  let j : Design m n p := ⟨true,1,_,_,w,u,_,r,hw,hn,hp,some (chips q _ _ _ v)⟩
  exact ⟨j,⟨rfl,rfl,rfl,rfl,le_rfl,v,rfl⟩,hd,y.still he hz hD hA⟩

theorem range (he : 0 < η) (hz : 10*η ≤ ε) (hb : Stripe.MiddleBand α β x)
    (hs : BothShapes β x (599/200) η) : Range α β x ε η := by
  obtain ⟨q,C,L,hC,h⟩ := schedule he (Tariffs.mid hb) hs
  have hc : 0 < C := by linarith
  intro A
  obtain ⟨D,hD,hA⟩ := mild he A
  refine ⟨q,L,8*D*C,by positivity,fun m n p a hn hp ha hu => ?_⟩
  obtain ⟨w,u,r,hw,y,v⟩ := h m a ha hu
  let j : Design m n p := ⟨false,a,_,_,w,u,_,r,hw,hn,hp,some (chips q _ _ _ v)⟩
  exact ⟨j,⟨rfl,rfl,rfl,rfl,le_rfl,v,rfl⟩,y.phase hz hD hA⟩

theorem all_fees (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ Short ε η ∧
      Range (49/100) (41/50) (17/25) ε η ∧ Range (17/25) (91/100) (18/25) ε η := by
  obtain ⟨η,hη,he,hz⟩ := Tariffs.slack hε
  exact ⟨η,hη,he,short hη hz,range hη hz Stripe.medium (middle hη),
    range hη hz Stripe.high (high hη)⟩

end Rank2.OnlineSchedule

