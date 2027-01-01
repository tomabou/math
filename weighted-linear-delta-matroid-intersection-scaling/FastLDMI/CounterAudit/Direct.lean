import FastLDMI.CounterAudit.Inspection
import FastLDMI.Audit.MatrixLoops.Counter

/-! Use the decreasing-address controller with arbitrary stale contents for the local tables. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

def countdown (n : ℕ) (k : Fin n → Measured A)
    (old : Fin n → Option A := fun _ => none) : Measured (Fin n → A) :=
  let y := Audit.MatrixLoops.table (.given n) (issue k) old
  ⟨y.value,y.cost⟩

theorem countdown_ok (n : ℕ) (k : Fin n → Measured A) (old : Fin n → Option A) :
    countdown n k old = fillTable n k := by
  rw [countdown,Audit.MatrixLoops.table_exact]
  rfl

variable [DecidableEq V] [Field K]

def directFrame (h : V → V) (B : Matrix V V K) (f : V → K) (l : List V) :
    Measured ((n : ℕ) × (Fin n → V) × Scan.Data (Fin n) K) :=
  let z := positions l
  let n := z.result.1
  let p := z.result.2
  let g := countdown n (localHub h l n p)
  let r := countdown n (fun i => ⟨f (p i),3⟩)
  let w := countdown n (fun i => countdown n (fun j => ⟨B (p i) (p j),5⟩))
  ⟨⟨n,p,⟨g.result,Matrix.of w.result,r.result⟩⟩,z.time+g.time+r.time+w.time+12⟩

theorem directFrame_ok (h : V → V) (B : Matrix V V K) (f : V → K) (l : List V) :
    directFrame h B f l = loadFrame h B f l := by
  simp only [directFrame,countdown_ok]
  rfl

variable [DecidableEq K]

theorem direct_iff {h : V → V} {B : Matrix V V K} {f : V → K}
    {l : List V} {C : Audit.Sites.Chart V K l.length} {j : ℕ} :
    Audit.Sites.InspectRows h B l f C j ↔
    InspectAt (directFrame h B f l) ⟨l.length,C⟩ j := by
  rw [directFrame_ok,inspect_iff]

end Sizes
end
end FastLDMI.CounterAudit
