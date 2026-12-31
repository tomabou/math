import Rank2.Meso.Handler
import Rank2.Meso.Materialize
import Rank2.Meso.ShiftSpeed
import Rank2.Meso.Append

/-! All the services for an epoch use polynomial peak height and one common cost multiplier. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer Forest.Stripe Forest.Circuit

namespace Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}

theorem speed (hε : 0 < ε) : Speed ε := by
  obtain ⟨c,D,hD,hp⟩ := parts hε
  obtain ⟨E,Z,hE,hm⟩ := Meso.shift_speed hε
  obtain ⟨P,hz⟩ := space c Z
  refine ⟨cost,D+E,P,by decide,by positivity,?_,?_⟩
  · intro m n p b d w H hr a ha
    refine handler hr ha hp (by linarith) hz ?_
    intro s σ
    obtain ⟨q,t,hq,ht⟩ := hm m n p s hr.west hr.east σ
    exact realize hr ha hz (by linarith : E ≤ D+E) hq ht
  · intro m n p b w H hi hj hb hn he s hs a ha
    obtain ⟨q,hq⟩ := materialized he hb hn hs ha hi hj
    refine ⟨q,?_⟩
    intro K _ _ g h A L C R hA
    exact (hq K g h A L C R hA).weaken
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 387 ≤ cost)))
      ((Nat.le_add_right ..).trans (hz.total m H h))

end Delay
end Rank2.Meso
