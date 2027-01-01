import FastLDMI.Audit.Outside.Dispatch
import FastLDMI.Blocking.Pipe.Tier.LiteTenderNumeric

/-!
# Where the seed and previously served responses are charged

`Backend.invoice` is the numerical part of the ledger only. The second
component is already charged on the CPU. Here both derive from the same
request stream and include the actual fresh seed on its numerical side.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section

variable {I K D : Type}

def batch (p : Backend I K D) (l : Ledger I D) :
    Result (p.port.Table × Station.Inbox I K) :=
  let a := p.seed
  let r := issue p.port l a.value (fun _ => none)
  ⟨r.value,callWith 1+a.cost+callWith 3+r.cost+produce 1⟩

theorem batch_exact (p : Backend I K D) (l : Ledger I D) :
    let cpu := (p.port.feed l p.seed.value (fun _ => none)).2
    batch p l = ⟨((p.invoice l).value,cpu.value),(p.invoice l).cost+cpu.cost⟩ := by
  simp only [batch,ledger_exact,Backend.invoice,Backend.pack,reply]
  congr 1
  omega

theorem numeric_exact {N n : ℕ} {V W X : Type} [Fintype X] [LinearOrder X]
    [Field K] [DecidableEq K] {d : Arms.Dag.Order X} {q : Room d}
    (a : Lite.Layout (Fin N) q) (o : Arms.Dag.Order (Fin N))
    {s : Numeric.Service N V W K} (v : s.Valid n) (l : Ledger (Fin N) D) :
    let p := Backend.numeric a o D s
    let cpu := (p.port.feed l p.seed.value (fun _ => none)).2
    let z := Numeric.execution s l
    batch p l = ⟨(z.value,cpu.value),z.cost+cpu.cost⟩ := by
  dsimp only
  rw [batch_exact,Backend.exact_invoice v]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
