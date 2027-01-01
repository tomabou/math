import FastLDMI.ServiceSteps.Integrated
import FastLDMI.Audit.DemandTrace.Inquiry
import FastLDMI.Audit.Calls.Receipt

/-! # Positive frame costs and the uniform pointwise bound -/

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Global.Finder
noncomputable section
set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {T I K : Type} {n : ℕ} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] (c : Device T I K n)

theorem dispatch_paid (s : Slots (Axes T I)) (H : Finset (Axes T I)) (x : Arg T I K)
    (h : ∃ y k, request c s H x y k) :
    Calls.Linked (request c s H) x 0 Calls.pass (dispatch c s H x) := by
  have d : (request c s H).Deterministic := Platter.Concrete.routine_det (K:=K) c.terms c.pairs c.settings.axis
    c.valid c.width s H
  refine ⟨d,h,?_⟩
  intro y k e
  have r := Pulse.call_run (p:=request c s H) (x:=x) d (∅,∅,0) e
  exact ⟨r.1,r.2⟩

structure Protected : Prop where
  direct : ∀ s H x, (∃ y k, request c s H x y k) →
    Calls.Linked (request c s H) x 0 Calls.pass (dispatch c s H x)
  agrees : ∀ v live g,
    (Platter.Concrete.query c.terms c.pairs c.settings.axis c.valid c.width v live g).val =
      (dispatch c v.2.1 v.1 (args v live g)).val ∧
    (Platter.Concrete.query c.terms c.pairs c.settings.axis c.valid c.width v live g).time =
      38 + (dispatch c v.2.1 v.1 (args v live g)).time
  transfers : ∀ v live g,
    Calls.Linked (request c v.2.1 v.1) (args v live g) 38 Calls.pass
      (Platter.Concrete.query c.terms c.pairs c.settings.axis c.valid c.width v live g) →
    Calls.Linked (request c v.2.1 v.1) (args v live g) 0 Calls.pass
      (dispatch c v.2.1 v.1 (args v live g))

theorem protect : Protected c where
  direct := dispatch_paid c
  agrees v l g := ⟨select_value c v l g,query_time c v l g⟩
  transfers v l g u := dispatch_paid c _ _ _ u.paid

end
end FastLDMI.Audit.DemandTrace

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

theorem strict {l w : List (Detail n x y K)}
    (g : ∀ i ∈ l, 0 < unitCost a test n x y i)
    (h : List.Sublist w l) (ne : w ≠ l) :
    bill a test n x y (code w) < bill a test n x y (code l) := by
  rw [bill_eq,bill_eq]
  have k := sublist_budget (unitCost (K:=K) a test n x y) (v:=w) (w:=l) h g
  have u := h.length_le
  have j : w.length ≠ l.length := fun e => ne (h.eq_of_length e)
  omega

structure Bounded (a : IntegerAlgorithm) (test : ZeroOracle z)
    (J : IntegerInput n x y K) (s : LDMI.Result n x y)
    (r : ExecutionLog a test n x y) (C ε : ℝ) : Prop
    extends Issued a test J s r where
  searchCalls : letI := test.equality
    Audit.DemandTrace.Protected (install a.property K n x y).device
  every : ∀ t q, Roster.Executes a test J t q → Integrated a test r q
  deterministic : ∃! o : LDMI.Result n x y × List (Detail n x y K), Performs a test J o.1 o.2
  correct : ∀ t l, Performs a test J t l →
    IntegerSpec J t ∧ (∀ v ∈ code l, lowered v = true) ∧
    (∀ u ∈ l, 0 < unitCost a test n x y u) ∧
    (∀ w, List.Sublist w l → w ≠ l → bill a test n x y (code w) < bill a test n x y (code l)) ∧
    bill a test n x y (code l) ≤ r.cost ∧
    (bill a test n x y (code l) : ℝ) ≤ C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
      Real.log (2 + (maxWeight J : ℝ))

theorem bounded {C ε : ℝ} (hk : IsSkew J) (e : Evaluates a test J s r)
    (v : IntegerSpec J s)
    (b : (r.cost : ℝ) ≤ C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
      Real.log (2 + (maxWeight J : ℝ))) :
    Bounded a test J s r C ε := by
  letI := test.equality
  obtain ⟨q,g⟩ := (Roster.detailed hk e).issued
  have u : Performs a test J s (elaborate a test _ _ _ q) := ⟨q,g,rfl⟩
  refine ⟨issued hk e,Audit.DemandTrace.protect _,fun _ _ d => integrated e d,⟨(s,_),u,?_⟩,?_⟩
  · rintro ⟨t,l⟩ k
    exact Prod.ext (unique k u).1 (unique k u).2
  rintro t l ⟨p,h,rfl⟩
  have j := integrated e h
  have k := (Nat.le_add_right _ _).trans_eq j.budget
  exact ⟨(Roster.single g h).1 ▸ v,j.eliminated,j.positive,fun _ => strict j.positive,k,
    (Nat.cast_le.mpr k).trans b⟩

end
end FastLDMI.ServiceSteps
