import FastLDMI.Blocking.Pipe.Scalar.Source

/-! A merge is a table sweep. Fibre and class masks are formed by scalar membership and key reads, and representatives are found by an index scan. -/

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

def gateCode (d : Axis I) : Code K (150*(d.len+1))
    (fun x : (I → I) × I × I => fuse x.1 x.2.1 x.2.2) := by
  let q := Code.input K (((I → I) × I × I) × I)
  let f := q.first.first
  let z := f.atIdx d q.last
  let v := f.atIdx d q.first.last.last
  let w := f.atIdx d q.first.last.first
  refine Code.asFunction (Code.cap (Code.tab d (Code.branch (z.index d v) w z)) ?_) ?_
  · simp only [Atom.time];ring_nf;omega
  intro x;funext i;simp [fuse]

abbrev Paint (I : Type) := Finset I × (I → I) × I

def fiberCode (d : Axis I) : Code K (140*(d.len+1))
    (fun x : Paint I => fiber x.1 x.2.1 x.2.2) := by
  let q := Code.input K (Paint I × I)
  let h := q.first.first.mem d q.last
  let t := q.first.last.first
  let z := (t.atIdx d q.last).index d (t.atIdx d q.first.last.last)
  refine Code.asFunction (Code.cap (Code.mask d (h.conj z)) ?_) ?_
  · simp only [Atom.time];ring_nf;omega
  intro x;ext;simp [fiber]

def sharedCode (d : Axis I) : Code K (100*(d.len+1))
    (fun x : Finset I × Finset I => x.1 ∪ x.2) := by
  let q := Code.input K ((Finset I × Finset I) × I)
  let l := q.first.first.mem d q.last
  let r := q.first.last.mem d q.last
  refine Code.asFunction (Code.cap (Code.mask d (l.disj r)) ?_) ?_
  · simp only [Atom.time];ring_nf;omega
  intro x;ext;simp

def omitCode (d : Axis I) : Code K (100*(d.len+1))
    (fun x : Finset I × Finset I => x.1 \ x.2) := by
  let q := Code.input K ((Finset I × Finset I) × I)
  let l := q.first.first.mem d q.last
  let r := q.first.last.mem d q.last
  refine Code.asFunction (Code.cap (Code.mask d (l.conj r.negate)) ?_) ?_
  · simp only [Atom.time];ring_nf;omega
  intro x;ext;simp

def proxyCode (d : Axis I) : Code K (375*(d.len+1))
    (fun x : (I → ℕ) × Paint I =>
      d.indices.foldl (fun y i =>
        Arms.Dag.Order.pick (x.1,fiber x.2.1 x.2.2.1 x.2.2.2) i y) none) := by
  let t := Code.input K ((I → ℕ) × Paint I)
  refine Code.cap ((t.first.pair (t.last.seq (fiberCode K d))).seq (Arms.Dag.Order.peakCode K d)) ?_
  simp only [Atom.time];omega

abbrev DFS (I X K : Type) := Keyed I K × (I → X) × (X → X) × X

def walkMask (x : DFS I X K) :=
  x.1.2.1.filter (fun i => x.1.2.2 i ≠ 0 ∧ x.2.2.1 (x.2.1 i) ≠ x.2.2.1 x.2.2.2)

def dfsCode (d : Axis I) (f : Axis X) : Code K (400*(d.len+1))
    (fun x : DFS I X K =>
      d.indices.foldl (fun y i =>
        Arms.Dag.Order.pick (x.1.1,walkMask K x) i y) none) := by
  let q := Code.input K (DFS I X K × I)
  let u := q.first.first.last.first.mem d q.last
  let v := (q.first.first.last.last.atIdx d q.last).nz
  let a := q.first.last.last.first
  let t := a.atIdx f (q.first.last.first.atIdx d q.last)
  let z := (t.index f (a.atIdx f q.first.last.last.last)).negate
  let b : Code K (200*(d.len+1)) (walkMask K (I:=I) (X:=X)) := by
    refine Code.asFunction (Code.cap (Code.mask d (u.conj (v.conj z))) ?_) ?_
    · simp only [Atom.time];ring_nf;omega
    intro x;ext;simp [walkMask]
  refine Code.cap
    ((((Code.input K (DFS I X K)).first.first).pair b).seq (Arms.Dag.Order.peakCode K d)) ?_
  simp only [Atom.time];omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
