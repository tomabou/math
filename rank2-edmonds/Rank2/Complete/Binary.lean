import Rank2.Complete.Lengths

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.Complete
open UniformResult OnlineExtension Polynomial

variable {ε : ℝ}

open Precision Audit.Dense
variable {f : Resize.Algorithm} {z : ℝ} {full : Bool}

def Binary (f : Resize.Algorithm) : Prop :=
  ∃ P Q : ℕ[X], ∀ n p m,
    (∀ a : Data n p m ℚ, Lengths (A:=Data n p m) n p a (f ℚ bits a)
      (P.eval (binaryLength a))) ∧
    (∀ a : Buffers n p m ℚ, Promise 2 a →
      Lengths (A:=Buffers n p m) n p a (Resize.dense f bits a)
        (Q.eval (Audit.Dense.binary a)))

theorem binary (hε : 0 < ε) (hz : 0 < z)
    (hs : Statement f full (fun n p m => z * cost ε full n p m)) : Binary f := by
  obtain ⟨P,ht⟩ := hs
  obtain ⟨D,j,hj⟩ := clock hε hz
  refine ⟨allowance P D j,allowance (Audit.Dense.wrap P) D j,fun n p m => ?_⟩
  obtain ⟨w,hw,hf,hd,hb,hc⟩ := ht n p m
  have hy := hj full n p m w hw
  constructor
  · intro a
    obtain ⟨hr,hu,_⟩ := hf ℚ a bits
    have ha := binary_le a
    apply covers (A:=Data n p m)
      (fun _ he => stored_input a (ha.trans he)) (dimensions a)
      ((hb a).trans (eval_le _ ha)) _ (hu.trans ((Nat.le_add_left ..).trans hy))
    rw [hr]
    exact (Matrix.rank_le_card_height _).trans (by simp)
  · intro a hp
    obtain ⟨hr,hu,_⟩ := hd ℚ a bits hp
    have ha := Audit.Dense.length_le a
    apply covers (A:=Buffers n p m)
      (fun _ he i k l => Precision.scalar ((Audit.Dense.low a i k l).trans (ha.trans he)))
      (Audit.Dense.dimension_le a) ((hc a hp).trans (eval_le _ ha)) _ (hu.trans hy)
    rw [hr.rank]
    exact (Matrix.rank_le_card_height _).trans (by simp)

end Rank2.Complete

