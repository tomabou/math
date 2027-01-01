import FastLDMI.Gate.Finish

/-! # The bill of the ordered receipt sequence -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Gate
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 580000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Roster.Transcript n x y K}


open ServiceSteps
open Audit.DemandTrace (request)

structure Fact (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (r : ExecutionLog a test n x y) (v : List (Line n x y K))
    (C ε : ℝ) : Prop where
  correct : IntegerSpec J s
  back : let w := v.map (toFine ∘ ChargePairs.detach)
    Emits a test J s w ∧ Run a test n x y w v ∧
    v.map ChargePairs.ticks = w.map (fee a test n x y) ∧
    Replies a test n x y w ((v.filterMap ChargePairs.calls).map Prod.snd)
  positive : ∀ i ∈ v, 0 < ChargePairs.ticks i
  strict : ∀ u, List.Sublist u v → u ≠ v →
    (u.map ChargePairs.ticks).sum < (v.map ChargePairs.ticks).sum
  total : (v.map ChargePairs.ticks).sum = (v.filterMap ChargePairs.scalar).length +
    ((v.filterMap ChargePairs.calls).map (fun k => k.2.2.cost)).sum
  conservation : ∀ q, Roster.Executes a test J s q →
    (v.map ChargePairs.ticks).sum + residual a test n x y q = r.cost
  bound : (((v.map ChargePairs.ticks).sum : ℕ) : ℝ) ≤
    C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
      Real.log (2 + (maxWeight J : ℝ))

theorem fact {C ε : ℝ} {v : List (Line n x y K)} (sk : IsSkew J)
    (p : ServiceSteps.Certified a test J s r C ε) (g : Finishes a test J t v) :
    Fact a test J t r v C ε := by
  have h := readback sk g
  obtain ⟨w,d,f⟩ := g
  obtain rfl := (result (authentic sk d) _).mp f
  have m := p.specification t w d
  have e := ChargePairs.replay_exact a test n x y w
  have pos : ∀ u ∈ ChargePairs.replay a test n x y w, 0 < ChargePairs.ticks u := by
    intro u i
    have z' := List.mem_map_of_mem (f:=ChargePairs.ticks) i
    rw [e.each] at z'
    obtain ⟨o,j,b⟩ := List.mem_map.mp z'
    exact (m.positive o j).trans_eq b
  refine ⟨m.correct,h,pos,?_,?_,?_,?_⟩
  · intro u hu ne
    have b := sublist_budget ChargePairs.ticks hu pos
    have c := hu.length_le
    have ne' : u.length ≠ (ChargePairs.replay a test n x y w).length := fun e => ne (hu.eq_of_length e)
    omega
  · rw [e.total,e.orders,e.partialSum]
  · intro q r
    rw [e.each]
    exact (m.costs q r).2
  · rw [e.each]
    exact m.bound

end
end FastLDMI.Gate
