import FastLDMI.Blocking.Pipe.Scalar.Algebra

/-! Candidate probes, scalar slope elimination and reflected tests. All last-position scans run over an explicit finite axis. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable (K : Type) [Field K] [DecidableEq K]

variable [Fintype I]

def one (d : Axis I) (x : Keyed I K) :=
  d.indices.foldl (fun y i =>
    Arms.Dag.Order.pick (x.1,Kernel.mark K (x.2.1,x.2.2,x.2.2)) i y) none

def both (d : Axis I) (x : Query2 I K) :=
  d.indices.foldl (fun y i => Arms.Dag.Order.pick (x.1,Kernel.mark K x.2) i y) none

def selected (d : Axis I) (x : Query2 I K) :=
  match both K d x with
  | none => none
  | some i =>
    let z := if x.2.2.2 i = 0 then x.2.2.2 else later x.2.2.2 x.2.2.1 i
    if (one K d (x.1,x.2.1,z)).isSome then some i else none

def candidateCode (d : Axis I) : Code K (300*(d.len+1))
    (fun x : Query2 I K × I =>
      if x.1.2.2.2 x.2 = 0 then x.1.2.2.2 else later x.1.2.2.2 x.1.2.2.1 x.2) := by
  let q := Code.input K (Query2 I K × I)
  let a := q.first.last.last.first
  let b := q.first.last.last.last
  let z := (q.last.pair (b.pair a)).seq (triangular K d)
  refine Code.asFunction (Code.cap (Code.branch ((b.atIdx d q.last).use .isZero) b z) ?_) ?_
  · simp only [Atom.time];omega
  intro x;simp

def testCandidate (d : Axis I) : Code K (1100*(d.len+1))
    (fun x : Query2 I K × I =>
      let z := if x.1.2.2.2 x.2 = 0 then x.1.2.2.2 else later x.1.2.2.2 x.1.2.2.1 x.2
      if (one K d (x.1.1,x.1.2.1,z)).isSome then some x.2 else none) := by
  let q := Code.input K (Query2 I K × I)
  let s := (q.first.first.pair (q.first.last.first.pair (candidateCode K d))).seq
    (spotCode K d)
  refine Code.asFunction (Code.cap (Code.option s (.atom .no) ((q.last.fst I).use .yes)) ?_) ?_
  · simp only [Atom.time];omega
  intro x
  dsimp only [one,id_eq]
  split <;> rename_i e <;> rw [e] <;> rfl

def probeCode (d : Axis I) : Code K (1800*(d.len+1)) (selected K d) := by
  refine Code.cap (Code.option (Kernel.seek K d) (.atom .no) (testCandidate K d)) ?_
  simp only [Atom.time];omega

def reduced (d : Axis I) (x : Query2 I K) :=
  let y := x.2.2.2
  let z := x.2.2.1
  let h := match one K d (x.1,x.2.1,z) with
           | none => 0
           | some i => y i / z i
  y - h • z

def reduceCode (d : Axis I) : Code K (1000*(d.len+1)) (reduced K d) := by
  let q := Code.input K (Query2 I K)
  refine Code.cap (((slopeCode K d).pair q.last.last).seq (subtract K d)) ?_
  simp only [Atom.time];omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
