import FastLDMI.Execution.Frame.Handler
import FastLDMI.Audit.CallTree.Contents

/-! # Lower charges in each branch of the concrete dispatch -/

namespace FastLDMI.CallTree
open Global Numeric.Machine
noncomputable section
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

open Envelope Reduction Reduction.Physical Numeric Numeric.Entry

variable {K : Type} [Field K] [DecidableEq K] {m i : ℕ}

private theorem next (a b : ℕ) : 0 < a + 1 + b :=
  Nat.add_pos_left (Nat.succ_pos _) _

private theorem readQuery : 4 ≤ (16:ℕ) := by decide

theorem command_funded (p : Bank m i K) (b r q) :
    (commandPlan p b r q).funded := by
  cases q with
  | reset =>
    exact ⟨⟨Nat.one_pos,fun _ => next _ _⟩,fun _ =>
      ⟨next _ _,fun _ => ⟨⟨next _ _,fun _ =>
        ⟨next _ _,fun _ => ⟨show 4 ≤ (8:ℕ) by decide,fun _ => next _ _⟩⟩⟩,next _ _⟩⟩⟩
  | watch | batch => exact fun _ => ⟨le_rfl,fun _ => next _ _⟩
  | maximum => exact ⟨next _ _,fun _ => next _ _⟩
  | consume => exact ⟨next _ _,fun _ => next _ _⟩
  | prepare => exact ⟨le_rfl,fun _ => next _ _⟩
  | release => exact fun _ => ⟨next _ _,⟨next _ _,fun _ => next _ _⟩⟩
  | sizes => exact ⟨show 4 ≤ (13:ℕ) by decide,fun _ => next _ _⟩
  | width => exact ⟨⟨readQuery,fun _ => readQuery⟩,fun _ => next _ _⟩
  | raise =>
    exact ⟨⟨readQuery,fun _ => next _ _⟩,fun _ =>
      ⟨fun _ => ⟨show 4 ≤ (27:ℕ) by decide,fun _ => next _ _⟩,
        ⟨readQuery,fun _ => next _ _⟩⟩⟩
  | align => exact Nat.one_pos

theorem machine_funded (p : Bank m i K) (b r q) :
    (machinePlan p b r q).funded :=
  ⟨next _ _,fun z => command_funded p b z q⟩

theorem installed_funded (p : Bank m i K) (h : 0 < m) :
    (installed h p).Funded where
  mount _ := next _ _
  read _ := next _ _
  forest _ := show 4 ≤ (5:ℕ) by decide
  command x q := machine_funded p x.tree x.raw q

end
end FastLDMI.CallTree

