import Rank2.OnlineSecant.Leaf
import Rank2.OnlineSecant.Rise

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSecant
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant OnlineAssets OnlinePack
open UniformDense (fill Post fill_ok)
open UniformForest
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
   {G : Node m I} {σ : I ↪ Fin m}

structure Budget (c t s n N : ℕ) : Prop where
  low : 32 ≤ t
  localFee : 65536+4*(t+8*n) ≤ c
  stages : 10000000+c+100*(t+8*n)+s ≤ N

theorem Budget.step (h : Budget c t s (n+1) N) : Budget c (t+8) s n N := by
  obtain ⟨a,b,d⟩ := h
  constructor <;> omega

theorem Budget.base (h : Budget c t s n N) : 65536+4*t ≤ c := by
  have := h.localFee
  omega

theorem Budget.pile (h : Budget c t s n N) : OnlinePile.charge c t s ≤ N := by
  unfold OnlinePile.charge
  have := h.stages
  omega

variable {hd : 15 ≤ d}

abbrev PlanAt (hd : 15 ≤ d) (E : Engine d m (Channel p)) (y : Channel p)
    (s n c N : ℕ) :=
  ∀ (A : Wire) (I : Type) [Fintype I] [Address I] (G : Guard (Node m I))
    (σ : Guard (I ↪ Fin m)) (x : Frame m), Valid x σ.spec G.spec →
    ∀ (Z : Guard (Code A (Point d))) (Q R : Guard (Desk A m (Channel p) Unit (count G.spec.area)))
    (t : ℕ), EC Z.spec c t → Station Q.spec c t → Station R.spec c t → Budget c t s n N →
    FF' (Secant.solve hd E Unit y s n A I G.spec Z.spec Q.spec R.spec) (signals σ.spec) N (t+4)

end Rank2.OnlineSecant

