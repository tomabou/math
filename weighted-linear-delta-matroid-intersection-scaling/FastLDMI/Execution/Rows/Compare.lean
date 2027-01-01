import FastLDMI.Execution.Rows.Children

/-! # Entry comparison using finite child addresses -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

open Manual Arbor

variable {V W K : Type} [DecidableEq V] {v : Axis V} [Field K] [DecidableEq K]

def testTag (v : Axis V) (D : Finset V) (keep : Table v Bool)
    (C : Finset V) (o : Option (Layout v W K)) (t t' : Twig V K) :=
  match t,t',o with
  | .point,.point,_ => ref true
  | .pair F _,.pair G _,_ => do
    let A ← ref F
    let B ← ref G
    Seek.pair v C A B
  | .fork l φ x _,.fork ..,some p => do
    let a ← ref l
    let f ← ref φ
    let t ← ref x
    let p ← ref p
    branch D keep p a f t
  | _,_,_ => ref false

theorem tag_eq (v : Axis V) (D : Finset V) (keep : Seek.Mask V)
    (C : Finset V) (o : Option (Layout v W K)) (t t' : Twig V K) :
    testTag v D (limit v keep) C o t t' =
    Seek.tag v D keep C (o.map Subtype.val) t t' := by
  cases t <;> cases t' <;> cases o <;> rfl

end
end FastLDMI.Global.Slate.Rows

