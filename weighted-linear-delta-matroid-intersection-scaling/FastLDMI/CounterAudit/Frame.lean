import FastLDMI.CounterAudit.Tables

/-! Use the cursor returned by compaction in the index check and all three local tabulations. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

open Arms.Coordinates
variable [DecidableEq V]

def localHub (h : V → V) (l : List V) (n : ℕ) (p : Fin n → V)
    (i : Fin n) : Measured (Fin n) :=
  let k := Coordinates.seek (h (p i)) l
  let b : Steps.Evaluation Bool := ⟨decide (k.result < n),[.load,.load,.compare,.branch]⟩
  ⟨if q : b.value then ⟨k.result,of_decide_eq_true q⟩ else i,k.time+(5+b.events.length)⟩

theorem localHub_ok (h : V → V) (l : List V) (p : Fin l.length → V) :
    localHub h l l.length p = hubLookup h l p := by
  funext i
  simp only [localHub,decide_eq_true_eq]
  rfl

variable [Field K]

def loadFrame (h : V → V) (B : Matrix V V K) (f : V → K) (l : List V) :
    Measured ((n : ℕ) × (Fin n → V) × Scan.Data (Fin n) K) :=
  let z := positions l
  let n := z.result.1
  let p := z.result.2
  let g := fillTable n (localHub h l n p)
  let r := fillTable n (fun i => ⟨f (p i),3⟩)
  let w := fillTable n (fun i => fillTable n (fun j => ⟨B (p i) (p j),5⟩))
  ⟨⟨n,p,⟨g.result,Matrix.of w.result,r.result⟩⟩,z.time+g.time+r.time+w.time+12⟩

theorem loadFrame_ok (h : V → V) (B : Matrix V V K) (f : V → K) (l : List V) :
    loadFrame h B f l = observe (Sigma.mk l.length) (Audit.Sites.pack h B f l) := by
  rw [loadFrame,positions_ok]
  simp only [fillTable_ok,localHub_ok]
  rfl

theorem loadPacked_ok (h : V → V) (B : Matrix V V K) (f : V → K) (l : List V) :
    loadFrame h B f l = ⟨⟨l.length,(compact l).result,(packed h B f l).result⟩,
      (packed h B f l).time⟩ := by
  rw [loadFrame_ok]
  rfl

end Sizes
end
end FastLDMI.CounterAudit
