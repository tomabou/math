import FastLDMI.Audit.CallTree.Permits
import FastLDMI.Audit.CallTree.Contents

/-! # The service list and a one-invocation bound for each command -/

namespace FastLDMI.CallTree
open Envelope Reduction Reduction.Physical Numeric Numeric.Entry Global
noncomputable section
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

variable {K : Type} [Field K] [DecidableEq K] {m i n x y : ℕ}
  {p : Bank m i K} {h : 0 < m}


/-- The only possible service calls in the action-level expansion.
This is a list of actual typed operations, not a list of allowed prices. -/
inductive Service (p : Bank m i K) : Menu where
  | harvest : Service p (Harvest.Code.task (K:=K) p.cfg.both p.cfg.right m)
  | rebuild : Service p p.high.rebuild
  | watch (w : Fin i → ℤ) : Service p (p.high.watch w)
  | batch (w : Fin i → ℤ) : Service p (p.high.batch w)
  | prepare (w : Fin i → ℤ) :
      Service p (Tier.Tail.prepare p.cfg p.pricer w p.base p.power)
  | sizes : Service p p.motion.sizes
  | individual : Service p p.motion.individual
  | trial (z : Zone) : Service p (p.motion.trial z)
  | advance : Service p p.motion.advance
  | high : Service p p.motion.high
  | low (z : Zone) : Service p (p.motion.low z)

theorem command_permits (p : Bank m i K) (b r q) :
    (commandPlan p b r q).permits (Service p) 1 := by
  cases q with
  | reset =>
    exact ⟨0,1,le_rfl,⟨0,0,le_rfl,trivial,fun _ => trivial⟩,fun _ =>
      ⟨0,1,le_rfl,trivial,fun _ =>
        ⟨⟨0,1,le_rfl,trivial,fun _ => ⟨0,1,le_rfl,trivial,fun _ =>
          ⟨1,0,le_rfl,⟨.rebuild,le_rfl⟩,fun _ => trivial⟩⟩⟩,trivial⟩⟩⟩
  | watch => exact fun _ => ⟨1,0,le_rfl,⟨.watch _,le_rfl⟩,fun _ => trivial⟩
  | batch => exact fun _ => ⟨1,0,le_rfl,⟨.batch _,le_rfl⟩,fun _ => trivial⟩
  | maximum | consume => exact ⟨0,0,Nat.zero_le _,trivial,fun _ => trivial⟩
  | prepare => exact ⟨1,0,le_rfl,⟨.prepare _,le_rfl⟩,fun _ => trivial⟩
  | release => exact fun _ => ⟨trivial,⟨0,0,Nat.zero_le _,trivial,fun _ => trivial⟩⟩
  | sizes => exact ⟨1,0,le_rfl,⟨.sizes,le_rfl⟩,fun _ => trivial⟩
  | width =>
    exact ⟨1,0,le_rfl,⟨⟨.individual,le_rfl⟩,fun z => ⟨.trial z,le_rfl⟩⟩,fun _ => trivial⟩
  | raise =>
    exact ⟨⟨1,0,le_rfl,⟨.advance,le_rfl⟩,fun _ => trivial⟩,fun z =>
      ⟨fun _ => ⟨1,0,le_rfl,⟨.high,le_rfl⟩,fun _ => trivial⟩,
        ⟨1,0,le_rfl,⟨.low z,le_rfl⟩,fun _ => trivial⟩⟩⟩
  | align => exact trivial

theorem machine_permits (p : Bank m i K) (b r q) :
    (machinePlan p b r q).permits (Service p) 1 :=
  ⟨0,1,le_rfl,trivial,fun x => command_permits p b x q⟩

end
end FastLDMI.CallTree
