import FastLDMI.Execution.Locals.Stored

/-! # A local program expands the instruction on exactly its operands -/

open LDMI
namespace FastLDMI.Locals
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry Boundary
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3600
set_option maxHeartbeats 320000

variable {Γ Δ E A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
local notation "TreeStore" => Arbor.Store V K
local notation "Snap" => Install.Snapshot T I K
local notation "SceneT" => Scene T I K W
variable {p : Bank m i K}

variable [Field K] [DecidableEq K] {q : Pulse A} {x : Γ} {f : Plan m i K Γ A}

theorem Stored.expand (h : Stored p q x f) : Expand p q (f.eval p x) := by
  cases h with
  | boot h z =>
      rw [Locals.boot_eq]
      exact Expand.boot h z
  | forest x =>
      rw [Locals.forest_eq]
      exact Expand.forest x
  | answer x =>
      rw [Locals.bits_eq]
      exact Expand.answer x
  | register x =>
      rw [Locals.commit_eq]
      exact Expand.register x
  | align x =>
      exact Expand.align x
  | count s =>
      exact Expand.count s
  | zone j =>
      rw [Locals.arguments_eq]
      exact Expand.zone j
  | reset x =>
      rw [Locals.reset_eq]
      exact Expand.reset x
  | blank x =>
      rw [Locals.blank_eq]
      exact Expand.blank x
  | restore x Z =>
      rw [Locals.restore_eq]
      exact Expand.restore x Z
  | build x Z =>
      rw [Locals.prepareBuild_eq]
      exact Expand.build x Z
  | start r z x =>
      rw [Locals.start_eq]
      exact Expand.start r z x
  | upper r z x Z G =>
      rw [Locals.upper_eq]
      exact Expand.upper r z x Z G
  | band x e =>
      exact Expand.band x e
  | report r g =>
      rw [Locals.report_eq]
      exact Expand.report r g
  | maximum x w =>
      rw [Locals.panel_eq]
      exact Expand.maximum x w
  | consume x w b =>
      rw [Locals.consume_eq]
      exact Expand.consume x w b
  | prepare x l =>
      exact Expand.prepare x l
  | release x w =>
      rw [Locals.panel_eq]
      exact Expand.release x w
  | size r b =>
      rw [Locals.size_eq]
      exact Expand.size r b
  | query r b s h =>
      rw [Locals.ask_eq]
      exact Expand.query r b s h
  | move r b s g =>
      rw [Locals.ask_eq]
      exact Expand.move r b s g
  | high r b s e g =>
      rw [Locals.high_eq]
      exact Expand.high r b s e g
  | write r w =>
      rw [Locals.answer_eq]
      exact Expand.write r w
  | writeMove r δ k j =>
      rw [Locals.move_eq]
      exact Expand.writeMove r δ k j
  | writeLift r δ e j =>
      rw [Locals.lift_eq]
      exact Expand.writeLift r δ e j

end
end FastLDMI.Locals
