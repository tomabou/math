import FastLDMI.Blocking.Pipe.Scalar.Tags

/-! The only values obtained from the diagonal cache are legal block entries. Both index tests precede the matrix access in the branch instruction. Missing values are filled with zero. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable (K : Type) [Field K] [DecidableEq K]

abbrev Tile (I K : Type) := Finset I × (I → I → K) × I

def blockCode (d : Axis I) : Code K (120*(d.len+1))
    (fun x : Tile I K => block x.1 x.2.1 x.2.2) := by
  let q := Code.input K (Tile I K × I)
  let l := q.first.first.mem d q.first.last.last
  let r := q.first.first.mem d q.last
  let v := (q.first.last.first.atIdx d q.first.last.last).atIdx d q.last
  refine Code.asFunction (Code.cap (Code.tab d (Code.branch (l.conj r) v (.atom .zero))) ?_) ?_
  · simp only [Atom.time];ring_nf;omega
  intro x;funext i;simp [block]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
