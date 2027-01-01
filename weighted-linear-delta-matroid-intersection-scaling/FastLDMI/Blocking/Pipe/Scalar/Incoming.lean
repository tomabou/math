import FastLDMI.Blocking.Pipe.Scalar.Copies

/-! Translation of public tags, including clipping of speculative anonymous numbers, followed by a one-row activation test. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable (w : Zone I X K)

def tagCode : Program w 50 (w.ports.rename w.plan w.T) := by
  let x := Program.arg w X
  refine (Program.cap (Program.branch ((Read.publicNames w X).mx x) x
    ((Read.copies w X).rx x)) (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp [Ports.rename,Zone.publicNames,Zone.H]

def packCode : Program w 200 (fun x : Mail X I K => x.pack w.ports w.plan w.T) := by
  let p := Program.arg w (Mail X I K)
  let l := Program.opt (p.on .mail_tag) ((p.on .mail_number).seq (Read.serial w))
    ((tagCode w).snd _)
  let r := (p.on .mail_anchor).seq (tagCode w)
  refine (Program.cap ((l.pair (r.pair ((p.on .mail_x).pair (p.on .mail_y)))).on .packet)
    (by decide)).asFunction ?_
  rintro ⟨_,t,_,_,_⟩;cases t <;> rfl

def unpackCode : Compiled w 1300 (unpack (K:=K) w.ports w.plan w.sources w.live) := by
  refine ⟨((storeSome w).cap (by decide)).asFunction ?_,?_⟩
  · rintro ⟨a,b⟩
    cases a with
    | none => rfl
    | some j =>
      by_cases h : spot w.plan.row w.live j.x = none <;>
        simp only [accept,unpack,h,if_true,if_false]
  let j := Program.arg w (Mail X I K)
  let v := ((Read.live w _).testRow (j.on .mail_x)).present
  let q := Program.branch v ((packCode w).emit (Program.no w _ I)) (Program.quiet w _ _)
  refine ((simpleRelay w q).cap (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro a;cases a with
  | none => rfl
  | some j =>
    change some ((if (spot w.plan.row w.live j.x).isSome then _ else _),_) = _
    cases h : spot w.plan.row w.live j.x <;>
      simp only [report,unpack,h,if_true,if_false,reduceCtorEq] <;> rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
