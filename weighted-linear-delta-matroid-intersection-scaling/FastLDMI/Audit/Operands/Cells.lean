import FastLDMI.Audit.Operands.Activate

/-! # Closing the selector family

These are the four specializations used at the five callers, checked
independently in OperandAudit. Equality is of the full Pulse values. -/

open LDMI
namespace FastLDMI.Audit.Operands
open Global.Spoke
noncomputable section
variable {V U K : Type}

theorem project_fields (v : Axis V) (Z : V → Cell V K) :
    project v Z Cell.matrix = project v Z (Routine.engine.slot) ∧
    project v Z Cell.support = project v Z (Routine.writer.slot) ∧
    (project v Z Cell.matrix).time = 4 + v.len * 9 ∧
    (project v Z Cell.support).time = 4 + v.len * 9 :=
  ⟨rfl,rfl,(Routine.engine.project_exact v Z).2,(Routine.writer.project_exact v Z).2⟩

theorem access_fields (a : Axis U) (e : U → V) (m : V → V) (Z : V → Cell V K) :
    access a e m Z Cell.height = access a e m Z Column.height.slot ∧
    access a e m Z Cell.price = access a e m Z Column.price.slot ∧
    (access a e m Z Cell.height).time = 4 + a.len * 21 ∧
    (access a e m Z Cell.price).time = 4 + a.len * 21 :=
  ⟨rfl,rfl,(Column.height.access_exact a e m Z).2,(Column.price.access_exact a e m Z).2⟩

end
end FastLDMI.Audit.Operands
