import FastLDMI.Blocking.Pipe.Scalar.FreshCode

/-! Three reading states. The repeated-tree skip uses a checked split and a pending node count. A blocked acquisition reads a single token. -/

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

abbrev Idle (I X K : Type) := (I → I) × ActiveTape X I K
abbrev Start (I X K : Type) := TaskB I X K × ActiveTape X I K
abbrev Eat (I X K : Type) := TaskB I X K × ActiveTape X I K × ℕ × Finset I

def ingestCode : Program w 1900 (fun x : Idle I X K × Chit I X K =>
    ingest x.1.1 x.1.2 x.2) := by
  let p := Program.arg w (Idle I X K × Chit I X K)
  let j := Program.right w (Idle I X K × Chit I X K) (Pt × Bool)
  let a := Pt × Bool
  let b := (p.first.last.fst a).pair j.first
  let φ := p.first.first.fst a
  let u := (φ.pair ((j.first.on .face_root).pair (.make .trail_stop))).on .task
  let v := j.last.fst Ta
  let t := Program.right w ((Idle I X K × Chit I X K) × a) Ta
  let g := Program.branch v (((u.fst Ta).pair t).on .cur_start)
    (((φ.fst Ta).pair t).on .cur_idle)
  let step := (b.seq (admitBoth w)).bind g
  refine (Program.cap (Program.cases (p.last.view .chit) step
    ((p.first.on .cur_idle).fst _)) (by decide)).asFunction ?_
  rintro ⟨⟨φ,s⟩,t⟩
  cases t with
  | item j b => cases b <;> rfl
  | leaf | fork => rfl

def digCode : Program w 230 (fun x : Start I X K × Chit I X K =>
    dig x.1.1 x.1.2 x.2) := by
  let p := Program.arg w (Start I X K × Chit I X K)
  let k := Program.right w (Start I X K × Chit I X K) I
  let h := ((p.first.first.fst I).pair ((p.first.last.fst I).pair k)).on .cur_branch
  let b := p.first.on .cur_bottom
  let g := (b.fst (Pt × Bool)).matchPair ((b.fst Unit).matchPair h)
  refine (Program.cap ((p.pair (p.last.view .chit)).seq g) (by decide)).asFunction ?_
  rintro ⟨_,t⟩;cases t <;> rfl

def skipCode : Program w 230 (fun x : Eat I X K =>
    eat x.1 x.2.1 x.2.2.1 x.2.2.2 .leaf) := by
  let p := Program.arg w (Eat I X K)
  let s := p.last.first
  let n := p.last.last.first
  let v := p.last.last.last
  let test := (Program.init w _).binary n .less
  let a := (p.first.pair (s.pair ((n.via .prev).pair v))).on .cur_swallow
  let b := (p.first.pair (s.pair v)).on .cur_confirm
  refine (Program.cap (Program.branch test a b)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  rintro ⟨q,s,n,v⟩;cases n <;> simp [eat]

def eatCode : Program w 950 (fun x : Eat I X K × Chit I X K =>
    eat x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) := by
  let p := Program.arg w (Eat I X K × Chit I X K)
  let k := Program.right w (Eat I X K × Chit I X K) I
  let j := p.first.fst I
  let r := (j.last.last.first.use .inc).pair (j.last.last.last.setI k)
  let h := (j.first.pair (j.last.first.pair r)).on .cur_swallow
  let b := p.first.seq (skipCode w)
  let g := (b.fst (Pt × Bool)).matchPair ((b.fst Unit).matchPair h)
  refine (Program.cap ((p.pair (p.last.view .chit)).seq g)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  rintro ⟨_,t⟩;cases t <;> rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
