import FastLDMI.Blocking.Pipe.Scalar.Probe

/-! The final two-source test builds only the winning bit. The chosen pair in the logical reply remains available by replay on a paid prefix. -/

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

def residual (d : Axis I) (x : Query2 I K × I) :=
  let a := x.1.2.2.1
  let b := x.1.2.2.2
  if a x.2 = 0 then later b a x.2 else later a b x.2

def residualCode (d : Axis I) : Code K (450*(d.len+1)) (residual K d) := by
  let q := Code.input K (Query2 I K × I)
  let a := q.first.last.last.first
  let b := q.first.last.last.last
  let l := (q.last.pair (b.pair a)).seq (triangular K d)
  let r := (q.last.pair (a.pair b)).seq (triangular K d)
  refine Code.asFunction (Code.cap (Code.branch ((a.atIdx d q.last).use .isZero) l r) ?_) ?_
  · simp only [Atom.time];omega
  intro x;simp [residual]

def sourceTest (d : Axis I) (x : Query2 I K) :=
  match both K d x with
  | none => false
  | some i => (one K d (x.1,x.2.1,residual K d (x,i))).isSome

def bit {R : Type} : Code K 10 (fun x : Option R => x.isSome) := by
  refine Code.asFunction (Code.cap
    (Code.option (Code.input K (Option R)) (.atom (.flag false)) (.atom (.flag true))) ?_) ?_
  · simp only [Atom.time];omega
  intro x;cases x <;> rfl

def sourceCode (d : Axis I) : Code K (1900*(d.len+1)) (sourceTest K d) := by
  let q := Code.input K (Query2 I K × I)
  let s := (q.first.first.pair (q.first.last.first.pair (residualCode K d))).seq (spotCode K d)
  refine Code.cap (Code.option (Kernel.seek K d) (.atom (.flag false)) (s.seq (bit K))) ?_
  simp only [Atom.time];omega

variable {K} {x y : I → K} {o : Arms.Dag.Order I}

theorem sourceTest_eq :
    sourceTest K o.axis (o.key,S,x,y) = wins (source o S x y) := by
  unfold sourceTest source
  have v : both K o.axis (o.key,S,x,y) = o.last S (Route.offer x) (Route.offer y) := rfl
  rw [v]
  cases o.last S (Route.offer x) (Route.offer y) with
  | none => rfl
  | some i =>
    have w (x y : I → K) :
        (one K o.axis (o.key,S,later x y i)).isSome = wins (leaders o S x y i) := by
      change (o.last S (Route.offer (later x y i)) (Route.offer (later x y i))).isSome = _
      unfold leaders
      dsimp only
      split <;> rename_i h <;> rw [h] <;> rfl
    dsimp only [residual]
    split
    · exact w y x
    exact w x y

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
