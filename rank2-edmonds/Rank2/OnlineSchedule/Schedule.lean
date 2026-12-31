import Rank2.OnlineSchedule.Hardware

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSchedule
open Online Online.Ordinal
open Forest Forest.Stripe MM OnlineRect OAI.LinearAlgebra.MatrixExponent
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {α β x y e ε η : ℝ} {s : Bool} {u r p i j l : ℕ}
    {q z : UniformMM.Config}

open Tariffs

theorem schedule (he : 0 < η) (h : Tariffs.Band s α β x e) (hh : BothShapes β x e η) :
    ∃ (kit : Hardware) (C : ℝ) (L : ℕ), 100 ≤ C ∧ Schedule kit s α β x e η C L := by
  obtain ⟨q,z,v,B,D,hB,_,hD⟩ := hh
  let C := 100+(B:ℝ)+2*D
  have hc : 100 ≤ C := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) B,Nat.cast_nonneg (α := ℝ) D]
  refine ⟨⟨q,z,v⟩,C,B+D,hc,?_⟩
  intro m a ha hu
  obtain ⟨w,hw,ho,hi,h₁⟩ := hB _ (pos m)
  obtain ⟨u,hv,_,ht,h₂⟩ := hD _ (pos m)
  rw [side_one] at hv ht
  have h₃ := raise hw (Nat.mul_le_mul_right (width m) (Nat.le_add_right B D))
  have h₄ := raise hv (Nat.mul_le_mul_right (width m) (Nat.le_add_left D B))
  obtain ⟨r,p⟩ := ceiling h he hc ha hu
  have h₅ : (B:ℝ) ≤ C := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) D]
  have h₆ : 2*(D:ℝ) ≤ C := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) B]
  have h₇ : w ≤ a*r := by exact_mod_cast h₁.trans (p.pay h₅ le_rfl)
  have h₈ := p.epoch h ha hu (Nat.cast_nonneg D) h₆ h₂
  exact ⟨w,u,r,complete p he h ha hu h₃ h₄ h₇ h₈,p,
    outside ho (Nat.mul_le_mul_right (width m) (Nat.le_add_right ..)),
    inside hi (Nat.mul_le_mul_right (width m) (Nat.le_add_right ..)),
    inside ht (Nat.mul_le_mul_right (width m) (Nat.le_add_left ..))⟩

end Rank2.OnlineSchedule

