import FastLDMI.ServiceFees.Measured

/-! # The one flat run produced by the recorded execution -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.ServiceSteps
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
open Roster
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Transcript n x y K}

variable {C ε : ℝ}

theorem faithful (h : Bounded a test J s r C ε) {w : List (Op n x y K)}
    (e : Emits a test J t w) : Faithful a test J t r w C ε := by
  obtain ⟨l,g,rfl⟩ := e
  obtain ⟨ok,k,_,_,p,b⟩ := h.correct t l g
  obtain ⟨q,d,rfl⟩ := g
  refine ⟨measured _ _ _ _ _ _,ok,k,⟨q,d⟩,?_,p,b⟩
  intro u v
  obtain rfl := (Roster.single d v).2
  have a₁ := h.every t q d
  have a₂ := recover a test n x y (elaborate a test n x y q)
  rw [a₁.prices] at a₂
  exact ⟨a₂,a₁.budget⟩

structure Certified (a : IntegerAlgorithm) (test : ZeroOracle z)
    (J : IntegerInput n x y K) (s : LDMI.Result n x y)
    (r : ExecutionLog a test n x y) (C ε : ℝ) : Prop
    extends Bounded a test J s r C ε where
  allPrices : ∀ v : Op n x y K, 0 < fee a test n x y v
  allCalls : ∀ k : RoutineName n x y K, 0 < (method a test n x y k).2.cost
  flat : ∃! o : LDMI.Result n x y × List (Op n x y K), Emits a test J o.1 o.2
  specification : ∀ t w, Emits a test J t w → Faithful a test J t r w C ε

theorem certify (h : Bounded a test J s r C ε) : Certified a test J s r C ε := by
  refine ⟨h,fee_pos a test n x y,method_pos a test n x y,?_,fun _ _ e => faithful h e⟩
  obtain ⟨⟨u,l⟩,g,_⟩ := h.deterministic
  have e : Emits a test J u (code l) := ⟨l,g,rfl⟩
  refine ⟨(u,_),e,?_⟩
  rintro ⟨v,w⟩ k
  exact Prod.ext (single_flat k e).1 (single_flat k e).2

end
end FastLDMI.ServiceSteps
