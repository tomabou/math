import FastLDMI.Gate.Event
import FastLDMI.ServiceFees.Certified

/-! # Executing the flat instructions with partial procedures -/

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

/-- The operands of the run must be produced by the controller from J. -/
def Finishes (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (v : List (Line n x y K)) : Prop :=
  ∃ w, Emits a test J s w ∧ Run a test n x y w v

theorem emitted (sk : IsSkew J) {w : List (Op n x y K)}
    (e : Emits a test J s w) :
    Finishes a test J s (ChargePairs.replay a test n x y w) :=
  ⟨w,e,(result (authentic sk e) _).mpr rfl⟩

theorem finishes (sk : IsSkew J) {o v : List (Line n x y K)}
    (e : Finishes a test J s o) (d : Finishes a test J t v) : s = t ∧ o = v := by
  obtain ⟨w,f,h⟩ := e
  obtain ⟨u,g,k⟩ := d
  obtain ⟨rfl,rfl⟩ := single_flat f g
  exact ⟨rfl,((result (authentic sk f) _).mp h).trans ((result (authentic sk g) _).mp k).symm⟩

theorem termination_flat {C ε : ℝ} (sk : IsSkew J) (p : ServiceSteps.Certified a test J s r C ε) :
    ∃! e : LDMI.Result n x y × List (Line n x y K), Finishes a test J e.1 e.2 := by
  obtain ⟨⟨u,w⟩,d,_⟩ := p.flat
  have h := emitted sk d
  exact ⟨(_, _),h,fun _ f => Prod.ext (finishes sk f h).1 (finishes sk f h).2⟩

theorem readback (sk : IsSkew J) {v : List (Line n x y K)}
    (e : Finishes a test J s v) :
    let w := v.map (toFine ∘ ChargePairs.detach)
    Emits a test J s w ∧ Run a test n x y w v ∧
    v.map ChargePairs.ticks = w.map (fee a test n x y) ∧
    Replies a test n x y w ((v.filterMap ChargePairs.calls).map Prod.snd) := by
  obtain ⟨w,d,f⟩ := e
  obtain rfl := (result (authentic sk d) _).mp f
  have p := ChargePairs.replay_exact a test n x y w
  dsimp only
  rw [p.input]
  refine ⟨d,f,p.each,(replies (authentic sk d) _).mpr ?_⟩
  rw [p.returns,List.map_map]
  rfl

end
end FastLDMI.Gate
