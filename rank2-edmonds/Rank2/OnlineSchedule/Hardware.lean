import Rank2.OnlineSchedule.Choices

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSchedule
open Online Online.Ordinal
open Forest Forest.Stripe MM OnlineRect OAI.LinearAlgebra.MatrixExponent
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {α β x y e ε η : ℝ} {s : Bool} {u r p i j l : ℕ}
    {q z : UniformMM.Config}

structure Hardware where
  query : UniformMM.Config
  update : UniformMM.Config
  total : UniformMM.Config

open OnlineDelay Tariffs

def Devices (h : Hardware) (m b d w u H : ℕ) : Prop :=
  Outer ⟨h.query,boost*width m,8*d⟩ (8*width m) (8*b) (8*d) w H ∧
  OnlineRect.Inner ⟨h.update,boost*width m,8*d⟩ (8*width m) (8*b) (8*d) w H ∧
  OnlineRect.Inner ⟨h.total,boost*width m,8*b⟩ (8*width m) (8*width m) (8*b) u H

def chips (h : Hardware) (m b d : ℕ) (v : Devices h m b d w u H) : Chips m b d w u H :=
  ⟨⟨h.query,boost*width m,8*d⟩,⟨h.update,boost*width m,8*d⟩,
    ⟨h.total,boost*width m,8*b⟩,v.1,v.2.1,v.2.2⟩

theorem outside {t : Kernel} (h : Outer t m b d w H) (hi : H ≤ i) :
    Outer t m b d w i :=
  ⟨h.size,h.cost,fun J T _ _ _ _ hj ht => (h.valid J T hj ht).weaken le_rfl hi⟩

theorem inside {t : Kernel} (h : OnlineRect.Inner t m b d w H) (hi : H ≤ i) :
    OnlineRect.Inner t m b d w i :=
  ⟨h.size,h.cost,fun I J _ _ _ _ hu hj => (h.valid I J hu hj).weaken le_rfl hi⟩

def Schedule (h : Hardware) (s : Bool) (α β x e η C : ℝ) (L : ℕ) :=
  ∀ m a, side (width m) α ≤ a → a ≤ side (width m) x →
    ∃ w u r, Terms s m a (side (width m) β) (side (width m) x) w u (L*width m) r ∧
      Due m a r e η C ∧ Devices h m (side (width m) β) (side (width m) x) w u (L*width m)

end Rank2.OnlineSchedule

