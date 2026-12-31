import Rank2.OnlineDelay.Execution
import Rank2.OnlineLocal.Guard
import Rank2.OnlineDelay.Increase
import Rank2.Meso.Speed
import Rank2.Forest.Services

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineDelay
open Online
open Forest Meso Meso.Delay OnlineRect Internal Polynomial Run Forest.Circuit
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable {ε : ℝ} {p : ℕ} {D : ℝ} {P : ℕ[X]}

theorem enhance (hε : 0 < ε) (h : Ready ε) :
    ∃ (k : ℕ) (E : ℝ) (Q : ℕ[X]) (u : Driver ε k E Q) (c a : ℕ),
      Charges ε k E Q ∧ Nonempty (Runs u.service c a) := by
  obtain ⟨f,c,a,k,D,P,hr,hc⟩ := h
  obtain ⟨l,E,Q,hq⟩ := Meso.Delay.speed hε
  have hp := hc.pos
  have ht := hq.pos
  have hf : Correct f ε (k+l) (D+E) (P+Q) :=
    correct_more hc (Nat.le_add_right ..) (by linarith) (fun i => by rw [eval_add]; omega)
  exact ⟨_,_,_,⟨f,hf⟩,c,a,charges_more hq (Nat.le_add_left ..)
    (by linarith) (fun i => by rw [eval_add]; omega), hr⟩

open Forest.Epoch

structure Controls (f : Rates) (c a : ℕ) where
  driver : Guard (Driver f.η f.c f.slow f.accessP)
  uses : f.driver = some driver.spec
  run : Runs driver.spec.service c a

variable {f : Rates} {j : Design m n p}

def Controls.device (u : Controls f c a) (v : Chips m j.block j.step j.w j.dense j.H)
    (hv : j.chips = some v) (s : ℕ) (hs : s ≤ j.block) :
    Access (f.device j s hs) c a := by
  unfold Rates.device
  rw [u.uses,hv]
  exact u.run.access v.query m n p j.block j.step s

end Rank2.OnlineDelay

