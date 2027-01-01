import FastLDMI.Audit.CallTree.Receipt
import FastLDMI.Audit.CallTree.Wire
import FastLDMI.Audit.DigitSteps.Code

/-! # Nested calls for both variants of a digit -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Entry Steps
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3500

variable {K X : Type} [Field K] {m i : ℕ} {C : StorageOps m i K X}
  {E : ChartEngine m i K X} {h : 0 < m}


/-- The engine starts on the tree and store actually returned by startup.
The numerical execution chooses its own terminal node. The only arguments
to the reader and final projection are values obtained on this path. -/
structure Child (C : StorageOps m i K X) (E : ChartEngine m i K X)
    (h : 0 < m) (s : Source m i K X) where
  start : Material C h s
  last : ChartNode m i X
  numerical : Log E
  path : Digit E start.output last numerical
  read : Paid C.read last.raw

namespace Child

variable {s : Source m i K X}

def project (d : Child C E h s) : Scaling.DigitSteps.Local (Reply m i X) :=
  Scaling.DigitSteps.eval Entries.project (d.last,d.read.result)

def reply (d : Child C E h s) : Reply m i X := d.project.value

theorem reply_eq (d : Child C E h s) : d.reply = (d.read.result,d.last) := rfl

theorem final_ops (d : Child C E h s) :
    d.project.log = [.right,.left,.writeLeft,.writeRight] := rfl

theorem commands_replay (d : Child C E h s) :
    Replay E d.start.output (commands d.numerical) d.last :=
  d.path.replay

/-- The numerical and physical receipts are fixed by the starting
argument. There is no independent choice of log, even at equal total cost. -/
theorem unique (a b : Child C E h s) (d : C.Determinate)
    (q : Numeric.Deterministic E.op) : a = b := by
  cases a with
  | mk a _ _ p r =>
    cases b with
    | mk b _ _ u v =>
      obtain rfl := Material.unique d a b
      obtain ⟨rfl,rfl⟩ := p.unique q u
      obtain rfl := Paid.unique r v d.read
      rfl

end Child

end FastLDMI.CallTree
