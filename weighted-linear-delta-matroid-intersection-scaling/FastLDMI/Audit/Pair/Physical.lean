import FastLDMI.Audit.Pair.Restore
import FastLDMI.Blocking.Pipe.Tier.LitePhysicalService

/-! # Aggregating search, installation, table construction and decoding -/

namespace FastLDMI
open LDMI Blocking Blocking.Tree
open Blocking.Route Blocking.Route.Pipe Blocking.Route.Pipe.Memo
open Blocking.Route.Pipe.Memo.Conveyor Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset Micro Arms.Dag
open MM (Result Bound tabulate)
open Control
noncomputable section
namespace Pairing
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.Power
open Blocking.Tree.BandInput

set_option synthInstance.maxSize 2300
set_option maxRecDepth 3200
set_option maxHeartbeats 280000

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}

variable (z : BandInput d V W D K)

omit [DecidableEq K] in
theorem same_deliveries (x : Curve.Schedule) (p q : SearchResult d D K)
    (e : p.value.1 = q.value.1) :
    z.deliveries x p = z.deliveries x q := by
  rw [BandInput.deliveries,BandInput.deliveries,e]

theorem same_extraction (y : BandInput.Prepared d D K) (p q : SearchResult d D K)
    (e : p.value.2 = q.value.2) : z.extract y p = z.extract y q := by
  rw [← read_eq,← read_eq,e]

open Swift

def publish (y : BandInput.Prepared d D K) (u : Swift.Answer d D K)
    (b : MM.Result (Swift.Plot d D K)) (e : MM.Result (Swift.Display d D K)) :
    MM.Result (Swift.Solution d D K) :=
  let setup := Swift.publicSetup z y
  ⟨⟨u.value.1,e.value.choice,e.value.color⟩,
    u.cost+setup.cost+60+b.cost+e.cost+200⟩

theorem publish_eq (y : BandInput.Prepared d D K) (u : Swift.Answer d D K)
    (b : MM.Result (Swift.Plot d D K)) (e : MM.Result (Swift.Display d D K)) :
    publish z y u b e = Swift.physicalValue z y u b e := rfl

theorem includes_answer (y : BandInput.Prepared d D K) (u : Swift.Answer d D K)
    (b : MM.Result (Swift.Plot d D K)) (e : MM.Result (Swift.Display d D K)) :
    u.cost + b.cost + e.cost ≤ (Swift.physicalValue z y u b e).cost := by
  rw [← publish_eq]
  simp only [publish]
  omega

end Pairing
end
end FastLDMI
