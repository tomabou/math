import FastLDMI.Execution.Stored.Issued
import FastLDMI.Execution.Stored.Shape

/-! # A finite presentation for every terminating execution -/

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

/-- Different records can describe the same saved cell. The decoded
instructions, their individual prices and the answer are unique. -/
structure Evidence (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (r : ExecutionLog a test n x y) : Prop where
  width : columns (rows (labels n x y)) (labels n x y) = 416*n + 400*x + 400*y + 845
  linear : columns (rows (labels n x y)) (labels n x y) ≤ 845*(1+n+x+y)
  storage : slots n x y = points n x y * ((Nat.log2 (points n x y)+1) *
    (2*Cache.SizePlan.fan (Global.size (labels n x y))))
  active : Active a test n x y
  issued : ∃ d : Script n x y K, Runs a test J s d
  records : ∀ t q, Roster.Executes a test J t q →
    Ready test n x y q ∧
    ∃ d : Script n x y K, Runs a test J t d ∧ decode test n x y d = q ∧
      d.length = q.length ∧
      d.map (price a test n x y) = q.map (Roster.charge a test n x y)
  equivalent : ∀ t k, FastLDMI.Executes a test J t k ↔
    ∃ d : Script n x y K, Runs a test J t d ∧ k = cost a test n x y d
  unique : ∀ t o d w, Runs a test J t d → Runs a test J o w →
    t = o ∧ decode test n x y d = decode test n x y w ∧
      d.map (price a test n x y) = w.map (price a test n x y)
  exact : ∀ t d, Runs a test J t d →
    t = s ∧ r.cost = cost a test n x y d ∧
    (∀ v ∈ d, 0 < price a test n x y v) ∧ d.length ≤ r.cost

theorem certify (u : Active a test n x y) (k : IsSkew J) (e : Evaluates a test J s r) :
    Evidence a test J s r := by
  obtain ⟨q,g⟩ := (Roster.detailed k e).issued
  obtain ⟨_,d,h,_⟩ := issues u g
  exact ⟨columns_affine ..,columns_bound ..,slots_formula ..,u,⟨d,h⟩,fun _ _ => issues u,observable u k,fun _ _ _ _ => same,
    fun _ _ => exact_cost e⟩

end
end FastLDMI.Saved
