import FastLDMI.Execution.Stored.Support

/-! # Charging the same handlers on each finite representation -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Roster.Transcript n x y K}

/-- Charge obtained by applying the fixed decoder and the same handler as
on the issued transcript. There is no time field in the operand record. -/
def price (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (j : EntryType n x y K) := Roster.charge a test n x y (lower test n x y j)

def cost (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (d : Script n x y K) := (d.map (price a test n x y)).sum

def Runs (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (d : Script n x y K) :=
  Roster.Executes a test J s (decode test n x y d)

variable {d w : Script n x y K}

theorem prices (g : decode test n x y d = q) :
    d.map (price a test n x y) = q.map (Roster.charge a test n x y) := by
  rw [← g,decode,List.map_map]
  rfl

theorem spent (g : decode test n x y d = q) :
    cost a test n x y d = Roster.elapsed a test n x y q :=
  congrArg List.sum (prices (a:=a) g)

theorem count (g : decode test n x y d = q) : d.length = q.length := by
  rw [← g,decode,List.length_map]

theorem same (u : Runs a test J s d) (v : Runs a test J t w) :
    s = t ∧ decode test n x y d = decode test n x y w ∧
    d.map (price a test n x y) = w.map (price a test n x y) := by
  obtain ⟨a₀,b⟩ := Roster.single u v
  exact ⟨a₀,b,(prices (a:=a) b).trans (prices (a:=a) (test:=test) (d:=w) rfl).symm⟩

end
end FastLDMI.Saved
