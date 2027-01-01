import FastLDMI.Blocking.Pipe.Scalar.SourceStage

/-! A first relay submits a marked request and copies a reference only. The next relay reads the paid pair, tests its right operand, and supplies a fresh external name. -/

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

variable (D : Type)

def terminalCode : Compiled w 100 (terminalStream I K D) := by
  refine ⟨((storeSome w).cap (by decide)).asFunction ?_,?_⟩
  · rintro ⟨a,b⟩;cases a <;> rfl
  let b := Program.arg w (Bid D I K)
  let m := b.yes.note (Program.no w _ I) (Program.flag w _ true)
  refine ((simpleRelay w m).cap (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;cases x <;> rfl

abbrev Marked (D I K : Type) := ℕ × Option (Bid D I K)

def openInput : Program w 100
    (accept (openPair (D₀:=D) (K:=K) w.plan.row w.live w.stamp)) := by
  let p := Program.arg w (Marked D I K × Bid D I K)
  refine (Program.cap (Program.opt p.first.last (p.first.first.pair p.last.yes)
    (p.first.fst _)) (by simp only [Micro.Atom.time];decide)).asFunction ?_
  rintro ⟨⟨n,b⟩,z⟩
  cases b with
  | none => rfl
  | some j =>
    by_cases h : spot w.plan.row w.live j.y = none <;>
      simp only [accept,openPair,h,if_true,if_false,id_eq]

def openOutput : Program w 1000
    (report (openPair (D₀:=D) (K:=K) w.plan.row w.live w.stamp)) := by
  let p := Program.arg w (Marked D I K)
  let u := Program.arg w (Marked D I K × Bid D I K)
  let n := u.first.first
  let y := u.last.on .bid_y
  let j := (n.pair ((Program.no w _ X).pair ((n.seq (Read.stamp w)).pair
    ((u.last.on .bid_x).pair y)))).on .mail
  let halt := (n.pair (Program.no w _ (Bid D I K))).silent (Mail X I K)
  let go := (j.emit (Program.no w _ I)).finish
    ((n.use .inc).pair (Program.no w _ (Bid D I K)))
  let code := Program.branch ((Read.live w _).testRow y).present go halt
  refine (Program.cap (Program.opt p.last (Program.no w _ _) code)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  rintro ⟨n,b⟩
  cases b with
  | none => rfl
  | some j =>
    change (if (spot w.plan.row w.live j.y).isSome then _ else _) = _
    cases h : spot w.plan.row w.live j.y <;>
      simp only [report,openPair,h,if_true,if_false,reduceCtorEq] <;> rfl

def openCode : Compiled w 1000 (openPair (D₀:=D) (K:=K) w.plan.row w.live w.stamp) :=
  ⟨(openInput w D).cap (by decide),openOutput w D⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
