import FastLDMI.Blocking.Pipe.Scalar.DFSCode

/-! Raw walk emissions contain references and their address fields only. The left operand is erased on delivery, after the downstream prefetch relays have finished. -/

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

local notation "Ta" => ActiveTape X I K
local notation "Cu" => Cursor I X K
local notation "Tb" => TaskB I X K
local notation "Fa" => Face I X K
local notation "Pt" => Packet I X K
local notation "Ln" => Lane I K
local notation "Mt" => Mail X I K
local notation "Cl" => X → Option I
local notation "Pl" => List (Option I)

abbrev CargoOut (I X K : Type) := Output I (Mail X I K) (Cursor I X K)

def rawMail (s : Ta) (e : X) (tag : Option X) (x : I → K) : Mt :=
  ⟨s.child,tag,e,x,s.book.val e⟩

def resolve (H : Finset I) (m : Mt) : Mt :=
  {m with x := erase H m.x}

def resolveCode : Program w 180 (resolve (X:=X) (K:=K) w.H) := by
  let p := Program.arg w Mt
  let v := ((Read.suffix w _).collapse (p.on .mail_x)).pair (p.on .mail_y)
  let a := (p.on .mail_anchor).pair v
  exact Program.cap (((p.on .mail_number).pair ((p.on .mail_tag).pair a)).on .mail)
    (by decide)

def dispatchWalk (c : Machine I X) (A : I → I → K) (ps : Pl)
    (q : Tb) (m : Ta) (sk : Bool) (e : X) (t : Option X) (x : I → K) (h : Hook I X K) :
    CargoOut I X K :=
  let δ := c.deck m e
  match δ.scan m.book (weak c A x (ps.headD none)) with
  | none => some (⟨some (rawMail m e t x),none,false⟩,
      .pop q {m with child := m.child + 1} sk e h)
  | some i => some (⟨none,some (c.base i),false⟩,
      .walk q m sk e (δ.proxy m.book i) (δ.value m.book i)
        (.resume (δ.which m.book i) t x h))

def sendWalk : Program w 2800 (fun z : Pl × Walk I X K =>
    dispatchWalk w.plan w.matrix z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1
      z.2.2.2.2.2.1 z.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2) := by
  let D := Pl × Walk I X K
  let p := Program.arg w D
  let q := p.last.first
  let s := p.last.last.first
  let sk := p.last.last.last.first
  let e := p.last.last.last.last.first
  let eh := p.last.last.last.last.last
  let t := eh.first
  let x := eh.last.first
  let h := eh.last.last
  let test := (s.pair (e.pair (x.pair p.first))).seq (probeRow w)
  let v := (s.on .tape_child).pair (t.pair (e.pair (x.pair (s.valAt e))))
  let m := (v.on .mail).emit (Program.no w _ I)
  let r := q.pair ((s.seq (increment w)).pair (sk.pair (e.pair h)))
  let d := m.finish (r.on .cur_pop)
  let i := Program.right w D I
  let a := i.root.ord
  let b := s.fst I
  let y := b.replace a
  let g := (y.pair (eh.fst I)).on .hook_resume
  let l := (e.fst I).pair ((b.proxy a).pair ((b.valAt y).pair g))
  let j := ((q.fst I).pair (b.pair ((sk.fst I).pair l))).on .cur_walk
  let u := (Program.no w _ Mt).note i.root.yes (Program.flag w _ false)
  refine (Program.cap (Program.opt test d (u.finish j))
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro z
  unfold dispatchWalk
  dsimp only [id_eq]
  split <;> rename_i eq <;> first | rfl | (rw [eq] <;> rfl)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
