import FastLDMI.Execution.Boundary.Expand

/-! # Coverage and correctness of all local expansions -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 380000

variable {A B K : Type} {m i : ℕ} [Field K] [DecidableEq K]
variable {p : Bank m i K}

theorem available {q : Pulse A} (h : Origin p q) :
    ∃ x : Script p A, Expand p q x := by
  cases h with
  | boot a0 a1 => exact ⟨_,.boot a0 a1⟩
  | forest a0 => exact ⟨_,.forest a0⟩
  | answer a0 => exact ⟨_,.answer a0⟩
  | register a0 => exact ⟨_,.register a0⟩
  | align a0 => exact ⟨_,.align a0⟩
  | count a0 => exact ⟨_,.count a0⟩
  | zone a0 => exact ⟨_,.zone a0⟩
  | reset a0 => exact ⟨_,.reset a0⟩
  | blank a0 => exact ⟨_,.blank a0⟩
  | restore a0 a1 => exact ⟨_,.restore a0 a1⟩
  | build a0 a1 => exact ⟨_,.build a0 a1⟩
  | start a0 a1 a2 => exact ⟨_,.start a0 a1 a2⟩
  | upper a0 a1 a2 a3 a4 => exact ⟨_,.upper a0 a1 a2 a3 a4⟩
  | band a0 a1 => exact ⟨_,.band a0 a1⟩
  | report a0 a1 => exact ⟨_,.report a0 a1⟩
  | maximum a0 a1 => exact ⟨_,.maximum a0 a1⟩
  | consume a0 a1 a2 => exact ⟨_,.consume a0 a1 a2⟩
  | prepare a0 a1 => exact ⟨_,.prepare a0 a1⟩
  | release a0 a1 => exact ⟨_,.release a0 a1⟩
  | size a0 a1 => exact ⟨_,.size a0 a1⟩
  | query a0 a1 a2 a3 => exact ⟨_,.query a0 a1 a2 a3⟩
  | move a0 a1 a2 a3 => exact ⟨_,.move a0 a1 a2 a3⟩
  | high a0 a1 a2 a3 a4 => exact ⟨_,.high a0 a1 a2 a3 a4⟩
  | write a0 a1 => exact ⟨_,.write a0 a1⟩
  | writeMove a0 a1 a2 a3 => exact ⟨_,.writeMove a0 a1 a2 a3⟩
  | writeLift a0 a1 a2 a3 => exact ⟨_,.writeLift a0 a1 a2 a3⟩

theorem Expand.same {q : Pulse A} {x : Script p A} (h : Expand p q x) : Same x q := by
  cases h with
  | boot => exact boot_eq _ _ _
  | forest => exact forest_eq _ _
  | answer => exact bits_eq _ _
  | register => exact commit_eq _ _
  | align => exact Same.slot _
  | count => exact Same.slot _
  | zone => exact arguments_eq _ _
  | reset => exact reset_eq _ _
  | blank => exact blank_eq _ _
  | restore => exact restore_eq _ _ _
  | build => exact prepareBuild_eq _ _ _
  | start => exact start_eq _ _ _ _
  | upper => exact upper_eq _ _ _ _ _ _
  | band => exact Same.pair _ _
  | report => exact report_eq _ _ _
  | maximum => exact panel_eq _ .maximum _ _
  | consume => exact consume_eq _ _ _ _
  | prepare => exact Same.pair _ _
  | release => exact panel_eq _ .release _ _
  | size => exact size_eq _ _ _
  | query => exact ask_eq _ _ _ _ _
  | move => exact ask_eq _ _ _ _ _
  | high => exact high_eq _ _ _ _ _ _
  | write => exact answer_eq _ _ _
  | writeMove => exact move_eq _ _ _ _ _
  | writeLift => exact lift_eq _ _ _ _ _

end
end FastLDMI.Boundary
