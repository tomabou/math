import FastLDMI.Audit.MutableLease.Restore
import FastLDMI.Audit.Outside.DuelRead

/-! # The value and cost of the edits in the actual parsed token stream

Each old book is passed to just the current insertion. All later calls in
the affected branch are evaluated from the newly returned value. -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Steps Micro
noncomputable section
set_option maxHeartbeats 140000

open Blocking.Route Blocking.Route.Pipe.Memo.Conveyor
open Control
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] (w : Zone I X K)
local notation "Bk" => CacheBook I X K
local notation "Fd" => ForkData I X K
local notation "Si" => Sides I
local notation "Pick" => Bk × Reply I K


open Tokens
theorem parsed {ψ : I → I} {s : Sides I} {v : CacheBook I X K}
  {st st' : List (Stroke I X K)} {rs rs' : List (Reply I K)}
  {q : MM.Result (CacheBook I X K × Reply I K)}
  (h : Duel w ψ st rs v s st' rs' q) :
    ∃! d : DuelLog I X K, d.valid ∧ st = d.strokes ++ st' ∧ rs = d.answers ++ rs' ∧
      Invoice w (observe w ψ d v s) q ∧
      ∀ e ∈ (observe w ψ d v s).edits,
        (e.issue w).value = (e.exec w).value ∧ (e.issue w).events.length = (e.exec w).cost := by
  exact (Tokens.Duel.recover h).elim fun d a =>
    ⟨d,⟨a.1,a.2.1,a.2.2.1,
      Eq.mpr (congrArg (Invoice w (observe w ψ d v s)) a.2.2.2) (restore w ψ d v s),
      fun t _ => Ticket.exact w t⟩,
      fun t b => (DuelLog.parse b.1 a.1 (b.2.1.symm.trans a.2.1)
        (b.2.2.1.symm.trans a.2.2.1)).1⟩

end
end FastLDMI.Audit.MutableLease
