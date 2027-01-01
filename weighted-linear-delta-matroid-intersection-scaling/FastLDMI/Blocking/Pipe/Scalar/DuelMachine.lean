import FastLDMI.Blocking.Pipe.Scalar.FlatFrame

/-! Interpreter for the lane grammar. The right recursion is absent on a winning left answer. The first-failure read supplies its mask argument. -/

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

local notation "Bk" => CacheBook I X K
local notation "Si" => Sides I
local notation "Fd" => ForkData I X K
local notation "Rp" => Reply I K
local notation "Pn" => Plan I K
local notation "Pk" => PacketLog I X K
local notation "St" => Stroke I X K
local notation "Pair" => Bk × Option Pn
local notation "Pick" => Bk × Rp
open Control
variable {v m₀ : Bk} {r : Rp} {z : Pair} {j : Pick} {d₀ : PathLog I X K}
    {fl : FlatLog I X K} {job : DuelLog I X K} {p₀ : Pk} {s : Si} {g₀ : Fd}
def failureOf (j : Pick) : Finset I :=
  match j.2 with
  | .loss W => W
  | .win _ => ∅

namespace Control
def beginDuel := tokenRead 3 + readNode 0
def startProxy := beginDuel + fields 4 + callWith 6
def startFork := beginDuel + tokenRead 1 + fields 4 + callWith 2 + callWith 3 + callWith 4
def hasWon := readNode 2
def turnRight := fields 2 + readNode 1 + pair2 + callWith 4
end Control

def duelMachine (ψ : I → I) : DuelLog I X K → Bk → Si → MM.Result (Pick)
  | .same a b,m,s =>
    let t := (materializeMask w).run (m,b)
    let r := sealMachine w ψ a b s (m,.loss t.value)
    ⟨r.value,beginDuel+callWith 2+t.cost+formNode 1+pair2+callWith 5+r.cost+produce 2⟩
  | .proxy a b u v i j d,m,s =>
    let t := relayMachine w u v i j d m
    let y := prompt w b t.value
    let r := sealMachine w ψ a b s y.value
    ⟨r.value,startProxy+t.cost+callWith 2+y.cost+callWith 5+r.cost+produce 2⟩
  | .empty a b,m,s =>
    let r := sealMachine w ψ a b s (m,.loss s.2)
    ⟨r.value,beginDuel+tokenRead 0+fetch1+formNode 1+pair2+callWith 5+r.cost+produce 2⟩
  | .flat a b u d,m,s =>
    let t := frameFlat w b s u d m
    let r := sealMachine w ψ a b s t.value
    ⟨r.value,beginDuel+tokenRead 1+callWith 5+t.cost+callWith 5+r.cost+produce 2⟩
  | .early a b f d,m,s =>
    let q := borrow w m f
    let v := firstSides w ψ f s
    let t := duelMachine ψ d q.value v.value
    let y := liftMachine w ψ f t.value
    let r := sealMachine w ψ a b s y.value
    ⟨r.value,startFork+q.cost+v.cost+t.cost+hasWon+callWith 3+y.cost+callWith 5+r.cost+produce 2⟩
  | .again a b f d n,m,s =>
    let q := borrow w m f
    let v := firstSides w ψ f s
    let t := duelMachine ψ d q.value v.value
    let W := failureOf t.value
    let u := duelMachine ψ n t.value.1 (f.second s W)
    let y := unwindMachine w f s W u.value
    let r := sealMachine w ψ a b s y.value
    ⟨r.value,startFork+q.cost+v.cost+t.cost+hasWon+turnRight+u.cost+
      callWith 4+y.cost+callWith 5+r.cost+produce 2⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
