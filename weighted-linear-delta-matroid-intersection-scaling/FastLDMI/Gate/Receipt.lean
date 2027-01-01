import FastLDMI.Gate.Roster
import FastLDMI.Gate.Paid.FormWord
import FastLDMI.Gate.Views
import FastLDMI.ServiceFees.Flat

/-! # Removing the totalization from every root query in the emitted code -/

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

/-- The procedure judgment itself supplies the result and an exact price.
The extra unit is the dispatch instruction. -/
structure Matched {A B : Type} (p : Scaling.Task A B) (x : A)
    (y : ServiceSteps.Evaluation) (k : ℕ) : Prop where
  deterministic : p.Deterministic
  existsUnique : ∃! o : B × ℕ, p x o.1 o.2
  actual : ∀ b t, p x b t → y = ⟨B,⟨b,1+t⟩⟩ ∧ k = 1+t

theorem supplied {A B : Type} {p : Scaling.Task A B} {x : A} {r : Pulse B}
    (d : Audit.Calls.Linked p x 0 Audit.Calls.pass r) :
    Matched p x (pulseResult r) r.time := by
  refine ⟨d.det,?_,?_⟩
  · obtain ⟨b,k,e⟩ := d.paid
    exact ⟨(b,k),e,fun a f => Prod.ext (d.det f e).1 (d.det f e).2⟩
  intro b t g
  obtain ⟨h,u⟩ := d.trace _ _ g
  simp only [Audit.Calls.pass,Nat.add_zero,Nat.zero_add] at h u
  exact ⟨by rw [pulseResult,h,u],u⟩

def RootCalls (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (w : List (Op n x y K)) : Prop :=
  letI := test.equality
  let c := (ServiceSteps.install a.property K n x y).device
  ∀ a₀ H arg, Fine.entry (.routine a₀ H arg) ∈ w →
    Matched (request c a₀ H) arg (method a test n x y (.routine a₀ H arg))
      (fee a test n x y (.entry (.routine a₀ H arg)))

theorem rootCalls (sk : IsSkew J) {w : List (Op n x y K)}
    (g : Emits a test J s w) : RootCalls a test n x y w := by
  letI := test.equality
  obtain ⟨l,⟨q,e,rfl⟩,rfl⟩ := g
  let setup := ServiceSteps.install a.property K n x y
  let p := (machine a).selected K n x y
  intro a₀ H arg h
  change Fine.entry (.routine a₀ H arg) ∈ code (enterAll p setup q) at h
  obtain ⟨v,hv,m⟩ := List.mem_flatMap.mp h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  have d := Paid.word setup p u (fun α x e' => (serviceWords sk e u hu α x e').1) a₀ H arg m
  exact supplied ((Audit.DemandTrace.protect setup.device).direct a₀ H arg d)

def Prepared (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (w : List (Op n x y K)) : Prop :=
  letI := test.equality
  let c := (ServiceSteps.install a.property K n x y).device
  ∀ mate X A l g, Fine.entry (.form mate X A l g) ∈ w →
    Built c.settings mate X A l g

theorem prepared (sk : IsSkew J) {w : List (Op n x y K)}
    (g : Emits a test J s w) : Prepared a test n x y w := by
  letI := test.equality
  obtain ⟨l,⟨q,e,rfl⟩,rfl⟩ := g
  let setup := ServiceSteps.install a.property K n x y
  let p := (machine a).selected K n x y
  intro mate X A z' g h
  change Fine.entry (.form mate X A z' g) ∈ code (enterAll p setup q) at h
  obtain ⟨v,hv,m⟩ := List.mem_flatMap.mp h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  exact built (Paid.form_word setup p u
    (fun α x e' => (serviceWords sk e u hu α x e').2) mate X A z' g m)

structure Authentic (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (w : List (Op n x y K)) : Prop where
  roots : RootCalls a test n x y w
  views : Prepared a test n x y w

theorem authentic (sk : IsSkew J) {w : List (Op n x y K)}
    (g : Emits a test J s w) : Authentic a test n x y w :=
  ⟨rootCalls sk g,prepared sk g⟩

end
end FastLDMI.Gate
