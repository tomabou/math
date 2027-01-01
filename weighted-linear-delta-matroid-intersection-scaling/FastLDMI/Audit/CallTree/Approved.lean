import FastLDMI.Audit.CallTree.Origins

/-! # Case analysis on all requested actions and physical entry points -/

namespace FastLDMI.CallTree
open Envelope Reduction Reduction.Physical Numeric Numeric.Entry Global
noncomputable section
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

variable {K : Type} [Field K] [DecidableEq K] {m i n x y : ℕ}
  {p : Bank m i K} {h : 0 < m}


theorem command_listed (p : Bank m i K) (b r q) :
    (commandPlan p b r q).listed (Origin p) := by
  cases q with
  | reset =>
    exact ⟨⟨.count _,fun j => .zone j⟩,fun z =>
      ⟨.reset _,fun x =>
        ⟨⟨.blank x,fun a => ⟨.restore a _,fun t =>
          ⟨.build a t,fun g => .upper r z a t g⟩⟩⟩,.start r z x⟩⟩⟩
  | watch | batch => exact fun e => ⟨.band _ e,fun u => .report r u⟩
  | maximum => exact ⟨.maximum _ _,fun _ => .register _⟩
  | consume g => exact ⟨.consume _ _ g,fun _ => .register _⟩
  | prepare l => exact ⟨.prepare _ l,fun _ => .register _⟩
  | release => exact fun _ => ⟨.register _,⟨.release _ _,fun _ => .register _⟩⟩
  | sizes => exact ⟨.size r b,fun w => .write r w⟩
  | width s _ h =>
    exact ⟨⟨.query r b s h,fun _ => .query r b s h⟩,fun w => .write r w⟩
  | raise s _ g δ =>
    exact ⟨⟨.move r b s g,fun j => .writeMove r δ false j⟩,fun z =>
      ⟨fun e => ⟨.high r b s e g,fun j => .writeLift r δ e j⟩,
        ⟨.move r b s g,fun j => .writeMove r δ z.marked j⟩⟩⟩
  | align => exact .align r

theorem machine_listed (p : Bank m i K) (b r q) :
    (machinePlan p b r q).listed (Origin p) :=
  ⟨.register r,fun z => command_listed p b z q⟩

theorem installed_listed (p : Bank m i K) (h : 0 < m) :
    (installed h p).Listed (Origin p) where
  mount z := .boot h z
  read x := .answer x
  forest x := .forest x
  command x q := machine_listed p x.tree x.raw q

end
end FastLDMI.CallTree
