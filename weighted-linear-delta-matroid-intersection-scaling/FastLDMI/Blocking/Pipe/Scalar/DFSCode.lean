import FastLDMI.Blocking.Pipe.Scalar.PopCode

/-! Depth-first probing uses the suffix tile for each delayed pointer. The full column is never evaluated by this search. -/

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

abbrev ProbeRow (I X K : Type) := ActiveTape X I K × X × (I → K) × List (Option I)

def weakCode : Program w 175 (fun z : (I → K) × Option I =>
    weak w.plan w.matrix z.1 z.2) := by
  let p := Program.arg w ((I → K) × Option I)
  refine (Program.cap (Program.opt p.last p.first ((Read.diag w).snd _)) (by decide)).asFunction ?_
  rintro ⟨x,t⟩;cases t <;> rfl

def probeRow : Program w 700 (fun z : ProbeRow I X K =>
    (w.plan.deck z.1 z.2.1).scan z.1.book
      (weak w.plan w.matrix z.2.2.1 (z.2.2.2.headD none))) := by
  let p := Program.arg w (ProbeRow I X K)
  let t := p.last.last.last.headD (Program.no w _ I)
  let x := (p.last.last.first.pair t).seq (weakCode w)
  let z := (Read.row w _).pair ((Read.suffix w _).pair x)
  let r := ((p.first.on .tape_book).on .memo_key).pair p.last.first
  let v := z.pair ((Read.ids w _).pair r)
  exact Program.cap (v.seq (.iLoop w 400 (dfsCode K w.dia w.dex))) (by decide)

def walkKeys : Program w 1380 (fun z : Cl × ProbeRow I X K =>
    descendBits w.plan w.matrix z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  let p := Program.arg w (Cl × ProbeRow I X K)
  let i := Program.right w (Cl × ProbeRow I X K) I
  let s := p.last.first
  let l := p.last.last.last.last
  let q := (s.fst I).replace i.root.ord
  let g := ((p.first.fst I).rx q).cons (l.fst I)
  refine (Program.cap (Program.opt (p.last.seq (probeRow w)) l.tail g)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro z
  unfold descendBits
  dsimp only [id_eq]
  split <;> rename_i eq <;> first | rfl | (rw [eq] <;> rfl)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
