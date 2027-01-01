import FastLDMI.Execution.Number.Pages

/-! The sizing result is shared by setup and the page controller. Both value dependencies and the setup events refer to the same evaluations. -/

namespace FastLDMI.Steps
open Numeric Numeric.Dynamic Global Reduction.Physical Envelope
noncomputable section
set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
variable {K : Type} [Field K] {z : K → Bool} {n x y i m t D : ℕ}

theorem returned_chosen (P : Program) (n x y : ℕ) :
    let d := runSizing n x y
    Margin.Chosen d.value.2.2 P.degree 300 (afterSizing P.degree d).value := by
  dsimp only
  rw [(sizing_exact n x y).1]
  exact preparation_chosen P.positive n x y

def numberPages (P : Program) : Family := fun K _ _ n x y =>
  let d := runSizing n x y
  let r := afterSizing P.degree d
  loadedPages P K n x y d.value r.value (sizing_exact n x y).1 (returned_chosen P n x y)

theorem numberPages_eq (P : Program) : numberPages P = P.pages := by
  funext K _ _ n x y
  exact loadedPages_eq P K n x y (sizing_exact n x y).1 (returned_chosen P n x y)
    (preparation_exact P.degree n x y).1

/-- Count the actual setup events and the single continuation jump.
The body runs with the settings and dimensions returned by setup. -/
def numberPhysical (P : Program) (test : LDMI.ZeroOracle z)
    (J : IntegerInput n x y K) (s : LDMI.Result n x y) (t : ℕ) : Prop :=
  letI := test.equality
  let d := runSizing n x y
  let r := afterSizing P.degree d
  let pages := loadedPages P K n x y d.value r.value
    (sizing_exact n x y).1 (returned_chosen P n x y)
  ∃ p, Reduction.Exec pages.task J s p ∧ t = (r.events ++ [Event.jump]).length + p

theorem numberPhysical_iff (P : Program) (test : LDMI.ZeroOracle z)
    (J : IntegerInput n x y K) (s : LDMI.Result n x y) (t : ℕ) :
    numberPhysical P test J s t ↔
      ∃ p, Family.Exec (numberPages P) test J s p ∧
        t = (enterProgram P.degree n x y).events.length + p :=
  by simp only [numberPhysical,Family.Exec,numberPages,enterProgram,runPreparation]

theorem physical_number_iff (P : Program) (test : LDMI.ZeroOracle z)
    (J : IntegerInput n x y K) (s : LDMI.Result n x y) (t : ℕ) :
    P.Physical test J s t ↔ numberPhysical P test J s t := by
  rw [numberPhysical_iff,numberPages_eq,(enterProgram_exact P.degree n x y).2]
  rfl

end
end FastLDMI.Steps
