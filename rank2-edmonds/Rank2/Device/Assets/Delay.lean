import Rank2.OnlineDelay.Ready
import Rank2.OnlineDelay.Enhance

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Rank2.Device.Assets
open Meso Meso.Delay OnlineDelay Polynomial

theorem delayed {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : UniformMM.Config) (z : OnlineDelay.Schemes) (k : ℕ) (E : ℝ) (Q : ℕ[X])
      (u : OnlineDelay.Driver ε k E Q),
      Charges ε k E Q ∧ u.service = OnlineDelay.build V z := by
  obtain ⟨V,c,D,hD,hp⟩ := OnlineRect.parts hε
  obtain ⟨z,F,Z,hF,hm⟩ := OnlineDelay.moves hε
  obtain ⟨P,hz⟩ := space c Z
  have hc := OnlineDelay.correct hp hm hD hF hz
  obtain ⟨l,E,Q,hq⟩ := Meso.Delay.speed hε
  have hd := hc.pos
  have ht := hq.pos
  have hf : OnlineDelay.Correct (OnlineDelay.build V z) ε (cost+l) (D+F+E) (P+Q) :=
    correct_more hc (Nat.le_add_right ..) (by linarith) (fun i => by rw [eval_add]; omega)
  exact ⟨V,z,_,_,_,⟨_,hf⟩,charges_more hq (Nat.le_add_left ..)
    (by linarith) (fun i => by rw [eval_add]; omega),rfl⟩

end Rank2.Device.Assets
