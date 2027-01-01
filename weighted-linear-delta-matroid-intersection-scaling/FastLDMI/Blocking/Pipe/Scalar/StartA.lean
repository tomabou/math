import FastLDMI.Blocking.Pipe.Scalar.Interface

/-! A fresh ordered pair is announced and the first local split is sought. A returned split includes its request tag. -/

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

abbrev Shipment (I X K : Type) := Cargo I (Chit I X K)
abbrev Ann (I X K : Type) := (I → I) × (X → X) × Packet I X K
abbrev Rt (I X K : Type) := (I → I) × (X → X) × (I → K) × (I → K)

def front (w : Zone I X K) :=
  cart (inspect w.diag w.T w.plan)

def checkPair : Program w 1900 (fun q : Duo I K => probe w.plan.row w.H q.1 q.2) := by
  let p := Program.arg w (Duo I K)
  exact Program.cap ((Read.suffix w _).testPair p.first p.last) (by decide)

def announce : Program w 550 (fun u : Ann I X K =>
    report (front w) (.notify u.1 u.2.1 u.2.2)) := by
  let p := Program.arg w (Ann I X K)
  let φ := p.first
  let z := p.last.first
  let j := p.last.last
  let a := j.on .packet_a
  let b := j.on .packet_b
  let test := (z.rx a).index w.dex (z.rx b)
  let d := Program.no w (Ann I X K) I
  let msg := fun b : Bool => (((j.pair (.flag w _ b)).on .chit_item).pair d).emit d
  let u := (φ.pair z).on .fore_idle
  let v := (φ.pair ((z.joinGates a b).pair
    ((j.on .packet_x).pair (j.on .packet_y)))).on .fore_root
  refine (Program.cap (Program.branch test ((msg false).finish u) ((msg true).finish v))
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp only [report,front,cart,inspect,id_eq,decide_eq_true_eq]
  split <;> rfl

def leafMsg (P : Type) :=
  let d := Program.no w P I
  ((Program.make (w:=w) .chit_leaf).pair d).emit d

def Program.forkMsg {w : Zone I X K} {f : P → I → I} {g : P → I}
    (p : Program w n f) (q : Program w m g) :=
  let d := (p.ri q).yes
  ((q.on .chit_fork).pair d).emit d

def inspectRoot : Program w 3000 (fun u : Rt I X K =>
    report (front w) (.root u.1 u.2.1 u.2.2.1 u.2.2.2)) := by
  let p := Program.arg w (Rt I X K)
  let φ := p.first
  let z := p.last.first
  let xy := p.last.last
  let end₀ := (φ.pair (z.pair ((Read.zeroBits w _).pair (.make .ctxt_stop)))).on .fore_back
  let k := Program.right w (Rt I X K) I
  let j := (xy.first.fst I).pair ((xy.last.fst I).pair k)
  let l := ((φ.fst I).pair j).seq (enter w)
  let go := ((φ.fst I).pair ((z.fst I).pair (l.pair (j.on .ctxt_root)))).on .fore_look
  refine (Program.cap (Program.opt (xy.seq (checkPair w)) ((leafMsg w _).finish end₀)
    (((φ.fst I).forkMsg k).finish go))
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x
  dsimp only [report,front,cart,inspect,id_eq]
  split <;> rename_i e <;> rw [e] <;> rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
