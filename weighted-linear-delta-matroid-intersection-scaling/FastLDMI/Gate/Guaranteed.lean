import FastLDMI.Gate.Fact
import FastLDMI.Audit.Pair24.Joint

/-! # Guarded executions on the operands of the public algorithm -/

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

structure Guaranteed (a : IntegerAlgorithm) (test : ZeroOracle z)
    (J : IntegerInput n x y K) (s : LDMI.Result n x y)
    (r : ExecutionLog a test n x y) (C ε : ℝ) : Prop
    extends ServiceSteps.Certified a test J s r C ε where
  words : ∀ t q, Roster.Executes a test J t q →
    letI := test.equality
    ∀ u ∈ q, access (allowed (ServiceSteps.install a.property K n x y)) u
  finite : ∀ t w, Emits a test J t w → Authentic a test n x y w
  evaluated : ∀ t w, Emits a test J t w → Processed a test n x y w
  complete : ∃! e : LDMI.Result n x y × List (Line n x y K), Finishes a test J e.1 e.2
  trace : ∀ t v, Finishes a test J t v → Fact a test J t r v C ε
  simultaneous : ∃ w k v o, Recording.Records a test J s w ∧ Recording.Bill a test n x y w k ∧
    Movement.Runs a test J s v ∧ Emits a test J s o ∧
    ∃! d, ChargePairs.Same a test J s r w k v o d
  aligned : ∀ t w k v o, Recording.Records a test J t w → Recording.Bill a test n x y w k →
    Movement.Runs a test J t v → Emits a test J t o →
    t = s ∧ ∃! d, ChargePairs.Same a test J t r w k v o d

theorem guaranteed {C ε : ℝ} (sk : IsSkew J) (e : Evaluates a test J s r)
    (h : ServiceSteps.Certified a test J s r C ε) :
    Guaranteed a test J s r C ε :=
  ⟨h,fun _ _ d => serviceWords sk d,fun _ _ d => authentic sk d,
    fun _ _ d => processed (authentic sk d),termination_flat sk h,
    fun _ _ d => fact sk h d,ChargePairs.supplied sk e,fun _ _ _ _ _ => ChargePairs.align e⟩

end
end FastLDMI.Gate
