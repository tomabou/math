import FastLDMI.Blocking.Pipe.Provisioned

/-! Compiled scalar kernels for dense vector arithmetic. The result index is determined by Micro.Code syntax. The execution time is Micro.Code.time including loop controls and actual branch choices. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

section Kernels
variable (K : Type) [Field K] [DecidableEq K]

abbrev Column (I K : Type) := I → K
abbrev Duo (I K : Type) := (I → K) × (I → K)

def subtract (d : Axis I) : Code K (100*(d.len+1))
    (fun x : K × Duo I K => x.2.2 - x.1 • x.2.1) := by
  let z := Code.input K ((K × Duo I K) × I)
  let α := z.first.first
  let x := z.first.last.first.atIdx d z.last
  let y := z.first.last.last.atIdx d z.last
  refine Code.asFunction (Code.cap (Code.tab d (y.sub (α.mul x))) ?_) ?_
  · simp only [Atom.time];ring_nf;omega
  intro x;funext i;rfl

def triangular (d : Axis I) : Code K (150*(d.len+1))
    (fun x : I × Duo I K => later x.2.1 x.2.2 x.1) := by
  let z := Code.input K (I × Duo I K)
  let x := z.last.first.atIdx d z.first
  let y := z.last.last.atIdx d z.first
  refine Code.cap (((y.div x).pair z.last).seq (subtract K d)) ?_
  simp only [Atom.time];omega

def eraseCode (d : Axis I) : Code K (100*(d.len+1))
    (fun x : Finset I × (I → K) => erase x.1 x.2) := by
  let z := Code.input K ((Finset I × (I → K)) × I)
  let t := z.first.first.mem d z.last
  let y := z.first.last.atIdx d z.last
  refine Code.asFunction (Code.cap (Code.tab d (Code.branch t (.atom .zero) y)) ?_) ?_
  · simp only [Atom.time];ring_nf;omega
  intro x;funext i;simp [erase]

abbrev Keyed (I K : Type) := (I → ℕ) × Finset I × (I → K)
abbrev Query2 (I K : Type) := (I → ℕ) × Finset I × Duo I K

variable [Fintype I]

def spotCode (d : Axis I) : Code K (640*(d.len+1))
    (fun x : Keyed I K =>
      d.indices.foldl (fun y i =>
        Arms.Dag.Order.pick (x.1,Kernel.mark K (x.2.1,x.2.2,x.2.2)) i y) none) := by
  let z := Code.input K (Keyed I K)
  refine Code.cap ((z.first.pair (z.last.first.pair (z.last.last.pair z.last.last))).seq
    (Kernel.seek K d)) ?_
  simp only [Atom.time];omega

def slopeCode (d : Axis I) : Code K (800*(d.len+1))
    (fun x : Query2 I K =>
      match d.indices.foldl (fun y i =>
        Arms.Dag.Order.pick (x.1,Kernel.mark K (x.2.1,x.2.2.1,x.2.2.1)) i y) none with
      | none => 0
      | some i => x.2.2.2 i / x.2.2.1 i) := by
  let z := Code.input K (Query2 I K)
  let c := (z.first.pair (z.last.first.pair z.last.last.first)).seq (spotCode K d)
  let p := Code.input K (Query2 I K × I)
  let y := p.first.last.last.last.atIdx d p.last
  let x := p.first.last.last.first.atIdx d p.last
  refine Code.cap (Code.option c (.atom .zero) (y.div x)) ?_
  simp only [Atom.time];omega

end Kernels

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
