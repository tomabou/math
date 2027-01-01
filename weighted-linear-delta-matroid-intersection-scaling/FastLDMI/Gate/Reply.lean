import FastLDMI.Gate.Receipt

/-! # Procedure replies with a partial evaluation relation -/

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

/-- A dispatch followed by an actual execution of the task.
There is no case for an unsuccessful lookup. -/
def Returned {A B : Type} (p : Scaling.Task A B) (x : A) (y : Evaluation) : Prop :=
  ∃ b t, p x b t ∧ y = ⟨B,⟨b,1+t⟩⟩

theorem Matched.iff {A B : Type} {p : Scaling.Task A B} {arg : A}
    {v : Evaluation} {k : ℕ} (d : Matched p arg v k) (y : Evaluation) :
    Returned p arg y ↔ y = v := by
  constructor
  · rintro ⟨b,t,e,rfl⟩
    exact (d.actual b t e).1.symm
  · rintro rfl
    obtain ⟨⟨b,t⟩,e,_⟩ := d.existsUnique
    exact ⟨b,t,e,(d.actual b t e).1⟩

/-- The dispatcher for the non-scalar instructions. -/
def reply (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (k : RoutineName n x y K) (v : Evaluation) : Prop :=
  letI := test.equality
  let c := (ServiceSteps.install a.property K n x y).device
  match k with
  | .form mate X A l g => assembled c.settings mate X A l g v
  | .routine p H x => Returned (request c p H) x v
  | k => v = method a test n x y k

theorem present {w : List (Op n x y K)} {k : RoutineName n x y K}
    (h : k ∈ invocations w) : toFine (.inr k) ∈ w := by
  obtain ⟨u,g,f⟩ := List.mem_filterMap.mp h
  cases u with
  | inl a => cases f
  | inr b =>
    change some b = some k at f
    obtain rfl := Option.some.inj f
    obtain ⟨v,i,e⟩ := List.mem_map.mp g
    rw [← e,toFine_route]
    exact i

theorem agreed {w : List (Op n x y K)} (h : Authentic a test n x y w)
    (k : RoutineName n x y K) (i : k ∈ invocations w) (v : Evaluation) :
    reply a test n x y k v ↔ v = method a test n x y k := by
  letI := test.equality
  cases k with
  | form mate X A l g => exact (h.views mate X A l g (present i)).iff v
  | routine g H arg => exact (h.roots g H arg (present i)).iff v
  | _ => exact Iff.rfl

end
end FastLDMI.Gate
