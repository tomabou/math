import FastLDMI.Execution.Recording.Cut

/-! # A proof about every position of the recorded sequence -/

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

/-- Statement about the concrete stream, including every split of it. -/
structure Detailed (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (r : ExecutionLog a test n x y) : Prop where
  faithful : ∀ d e : Saved.Script n x y K, visible d = visible e → d = e
  issued : ∃ w : List (Datum K), Records a test J s w
  unique : ∃! o : LDMI.Result n x y × List ℕ,
    ∃ w, Records a test J o.1 w ∧ Bill a test n x y w o.2
  one : ∀ t w, Records a test J t w → ∃! l, Bill a test n x y w l
  clocks : ∀ t k, FastLDMI.Executes a test J t k ↔
    ∃ w l, Records a test J t w ∧ Bill a test n x y w l ∧ k = l.sum
  exact : ∀ t w l, Records a test J t w → Bill a test n x y w l →
    t = s ∧ l.sum = r.cost ∧ w.length = l.length ∧
      (∀ k ∈ l, 0 < k) ∧ w.length ≤ r.cost
  local_fee : ∀ v k m, Fee a test n x y v k → Fee a test n x y v m → k = m
  split : ∀ p q l, Bill a test n x y (p ++ q) l →
    ∃! u : List ℕ × List ℕ, Bill a test n x y p u.1 ∧ Bill a test n x y q u.2 ∧
      l = u.1 ++ u.2 ∧ l.sum = u.1.sum + u.2.sum
  strict : ∀ t w l, Records a test J t w → Bill a test n x y w l →
    ∀ p k q, l = p ++ k::q → (p ++ q).sum < r.cost

theorem detail (ev : Saved.Evidence a test J s r) :
    Detailed a test J s r :=
  ⟨fun _ _ => visible_injective,drives ev,outcome ev,fun _ _ => itemized,
    clocks ev,fun _ _ _ => amount ev,fun _ _ _ => unique_fee,
    fun _ _ _ => cut, fun _ _ _ u v p _ q => positive ev u v p q⟩

end
end FastLDMI.Recording
