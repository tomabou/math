import FastLDMI.Execution.Recording.Load
import FastLDMI.Execution.Recording.Detailed

/-! # A fixed compiler and one scalar charging rule per record -/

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

/-- Install a literal program once. The execution on a particular input is
observed through the sequence of scalar records and their separate charges. -/
def Executes (p : Source) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (w : List (Datum K)) (l : List ℕ) :=
  ∃ a : IntegerAlgorithm, load p = some a.val ∧ Records a test J s w ∧ Bill a test n x y w l

variable {p : Source}

theorem runs_iff (h : load p = some a.val) :
    Executes p test J s w l₁ ↔ Records a test J s w ∧ Bill a test n x y w l₁ := by
  constructor
  · rintro ⟨b,e,k⟩
    have f : b = a := single e h
    exact f ▸ k
  · exact fun k => ⟨a,h,k⟩

theorem answer (h : load p = some a.val) (ev : Detailed a test J s r) :
    ∃! o : LDMI.Result n x y × List ℕ,
      ∃ w, Executes p test J o.1 w o.2 := by
  simp only [runs_iff h]
  exact ev.unique

theorem time (h : load p = some a.val) (ev : Detailed a test J s r)
    (t : LDMI.Result n x y) (k : ℕ) :
    FastLDMI.Executes a test J t k ↔ ∃ w l, Executes p test J t w l ∧ k = l.sum := by
  simp only [runs_iff h,and_assoc]
  exact ev.clocks t k

theorem match_log (h : load p = some a.val) (ev : Detailed a test J s r)
    (u : Executes p test J t w l₁) :
    t = s ∧ l₁.sum = r.cost ∧ w.length = l₁.length ∧
    (∀ k ∈ l₁, 0 < k) ∧ w.length ≤ r.cost :=
  let v := (runs_iff h).mp u
  ev.exact _ _ _ v.1 v.2

end
end FastLDMI.Recording
