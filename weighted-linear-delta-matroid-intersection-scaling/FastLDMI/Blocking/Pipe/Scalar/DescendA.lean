import FastLDMI.Blocking.Pipe.Scalar.StartA

/-! The lookahead continuation is an ordinary stack frame. No recursive subforest is compared or copied upon return. -/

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

abbrev Sight (I X K : Type) := (I → I) × (X → X) × Lane I K × ContextA I K
abbrev ReturnA (I X K : Type) := (I → I) × (X → X) × Finset I × ContextA I K

def inspectLane : Program w 5000 (fun u : Sight I X K =>
    report (front w) (.look u.1 u.2.1 u.2.2.1 u.2.2.2)) := by
  let p := Program.arg w (Sight I X K)
  let φ := p.first
  let z := p.last.first
  let b := p.last.last.first
  let v := p.last.last.last
  let end₀ := (φ.pair (z.pair (b.seats.pair v))).on .fore_back
  let k := Program.right w (Sight I X K) I
  let j := (b.fst I).pair (k.pair (v.fst I))
  let l := ((φ.fst I).pair ((b.fst I).pair k)).seq (splitLeft w (Read.diag w))
  let go := ((φ.fst I).pair ((z.fst I).pair (l.pair (j.on .ctxt_left)))).on .fore_look
  let s := (b.screen.pair (b.on .lane_j).tile).seq (checkPair w)
  refine (Program.cap (Program.opt s ((leafMsg w _).finish end₀)
    (((φ.fst I).forkMsg k).finish go))
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x
  dsimp only [report,front,cart,inspect,id_eq,Lane.screen,Zone.diag]
  split <;> rename_i e <;> rw [e] <;> rfl

set_option maxHeartbeats 800000 in
def unwindA : Program w 3200 (fun u : ReturnA I X K =>
    report (front w) (.back u.1 u.2.1 u.2.2.1 u.2.2.2)) := by
  let p := Program.arg w (ReturnA I X K)
  let φ := p.first
  let z := p.last.first
  let M := p.last.last.first
  let v := p.last.last.last
  let a := (((φ.pair M).seq (recolor w)).pair z).on .fore_idle
  let E := Entry I K
  let j := Program.right w (ReturnA I X K) E
  let u := ((M.fst E).pair j).seq (proceed w)
  let b := ((φ.fst E).pair ((z.fst E).pair (u.pair (.make .ctxt_stop)))).on .fore_look
  let U := Lane I K × I × ContextA I K
  let l := Program.right w (ReturnA I X K) U
  let h := (l.first.pair (l.last.first.pair (M.fst U))).seq (splitRight w (Read.diag w))
  let g := (l.first.pair l.last.last).on .ctxt_right
  let c := ((φ.fst U).pair ((z.fst U).pair (h.pair g))).on .fore_look
  let D := Lane I K × ContextA I K
  let r := Program.right w (ReturnA I X K) D
  let q := r.first.seats.joinBits (M.fst D)
  let d := ((φ.fst D).pair ((z.fst D).pair (q.pair r.last))).on .fore_back
  let path := (a.fst Unit).matchPair (b.matchPair (c.matchPair d))
  refine (Program.cap (((p.pair (v.view .ctxt)).seq path).silent (Shipment I X K)) (by simp only [Micro.Atom.time];decide)).asFunction ?_
  rintro ⟨_,_,_,v⟩
  cases v <;> rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
