import FastLDMI.Blocking.Pipe.Scalar.Incoming

/-! The final two-column source test. It searches the pivot coordinate and then the residual, both with scalar scans. -/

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

def endTest : Program w 1960 (fun j : Mail X I K =>
    wins (source w.plan.row w.sources j.y j.x)) := by
  let p := Program.arg w (Mail X I K)
  let q := (Read.row w _).pair ((Read.sources w _).pair
    ((p.on .mail_y).pair (p.on .mail_x)))
  refine (Program.cap (q.seq (.iLoop w 1900 (sourceCode K w.dia))) (by decide)).asFunction ?_
  exact fun _ => sourceTest_eq ..

def endCode : Compiled w 2200 (finishScan (K:=K) (X:=X) w.plan.row w.sources) := by
  refine ⟨((storeSome w).cap (by decide)).asFunction ?_,?_⟩
  · rintro ⟨a,b⟩
    cases a with
    | none => rfl
    | some j =>
      cases h : wins (source w.plan.row w.sources j.y j.x) <;>
        simp only [accept,finishScan,h,if_true,if_false,reduceCtorEq]
  let m := (Program.make (w:=w) .unit).emit (Program.no w (Mail X I K) I)
  let q := Program.branch (endTest w) m (Program.quiet w _ _)
  refine ((simpleRelay w q).cap (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro a;cases a with
  | none => rfl
  | some j =>
    cases h : wins (source w.plan.row w.sources j.y j.x) <;>
      simp only [report,finishScan,h,if_true,if_false,reduceCtorEq] <;> rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
