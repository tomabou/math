import FastLDMI.Execution.Recording.Visible

/-! # Each instruction is charged once at its unique rate -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Recording
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 4300
set_option maxHeartbeats 410000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Roster.Transcript n x y K}
variable {d e : Saved.Script n x y K} {w z' : List (Datum K)} {l₁ l₂ : List ℕ}

theorem priced (a : IntegerAlgorithm) (test : ZeroOracle z) (d : Saved.Script n x y K) :
    Bill a test n x y (visible d) (d.map (Saved.price a test n x y)) := by
  induction d with
  | nil => exact .nil
  | cons u d ih => exact .cons ⟨u,rfl,rfl⟩ ih

theorem bill_unique (h : Bill a test n x y w l₁)
    (k : Bill a test n x y w l₂) : l₁ = l₂ := by
  unfold Bill at h k
  induction h generalizing l₂ with
  | nil => cases k; rfl
  | cons p _ ih =>
    cases k with
    | cons q r => exact congrArg₂ List.cons (unique_fee p q) (ih r)

theorem itemized (h : Records a test J s w) :
    ∃! l, Bill a test n x y w l := by
  obtain ⟨d,_,e⟩ := h
  rw [← e]
  exact ⟨_,priced a test d,fun _ h => bill_unique h (priced a test d)⟩

theorem realize (h : Records a test J s w) (k : Bill a test n x y w l₁) :
    ∃ d : Saved.Script n x y K, Saved.Runs a test J s d ∧ visible d = w ∧
      l₁ = d.map (Saved.price a test n x y) := by
  obtain ⟨d,e,p⟩ := h
  rw [← p] at k
  exact ⟨d,e,p,bill_unique k (priced a test d)⟩

end
end FastLDMI.Recording
