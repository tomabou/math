import FastLDMI.Execution.Rows.Load
import FastLDMI.Execution.Rows.Ticket

/-! # The child guard reads one Boolean at a finite column -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

open Manual Arbor

variable {V W K : Type} [DecidableEq V] {v : Axis V}

def checked (p : Layout v W K) (keep : Table v Bool) := do
  let g ← ref p.val.sheet
  let l ← ref g.sons
  let f ← ref (columns p.val.sizes p.property.2)
  Seek.every l fun i => do
    let n ← Pulse.read f i
    get keep i n

theorem checked_eq (p : Layout v W K) (keep : Seek.Mask V) :
    checked p (limit v keep) = Seek.done p.val keep := rfl

variable [Field K] [DecidableEq K]

def branch (D : Finset V) (keep : Table v Bool) (p : Layout v W K)
    (l : ℤ) (φ : V → K) (x : Bed V K) := do
  let C ← ref p.val.scope
  let s ← ref p.val.sheet
  let y ← ref s.x
  let t ← ref s.len
  let ψ ← ref s.φ
  let m ← ref x.m
  let n ← ref y.m
  let u ← ref x.q
  let w ← ref y.q
  let i ← intEq t l
  let r ← Seek.common v D C C u w
  let z ← Seek.names v C m n φ ψ
  let a ← Seek.links p.val x
  let b ← checked p keep
  let e ← Pulse.both i r
  let f ← Pulse.both z a
  let g ← Pulse.both e f
  Pulse.both g b

theorem branch_eq (D : Finset V) (keep : Seek.Mask V) (p : Layout v W K)
    (l : ℤ) (φ : V → K) (x : Bed V K) :
    branch D (limit v keep) p l φ x = Seek.forks v D keep p.val l φ x := by
  simp only [branch,Seek.forks,checked_eq]

end
end FastLDMI.Global.Slate.Rows

