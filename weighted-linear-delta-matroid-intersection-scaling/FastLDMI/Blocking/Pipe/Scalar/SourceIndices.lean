import FastLDMI.Blocking.Pipe.Scalar.MarkLoop

/-! Find both pivot indices in a paid scan of the source rows. -/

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
def seekPair (K : Type) [Field K] [DecidableEq K] (d : Axis I) (x : Query2 I K) :=
  match both K d x with
  | none => none
  | some i => (one K d (x.1,x.2.1,residual K d (x,i))).map (fun j => (i,j))

def seekPairCode (K : Type) [Field K] [DecidableEq K] (d : Axis I) :
    Code K (1950*(d.len+1)) (seekPair K d) := by
  let q := Code.input K (Query2 I K × I)
  let s := (q.first.first.pair (q.first.last.first.pair (residualCode K d))).seq (spotCode K d)
  let p := Code.input K ((Query2 I K × I) × I)
  let r := (p.first.last.pair p.last).use .yes
  refine Code.asFunction (Code.cap (Code.option (Kernel.seek K d)
    (.atom .no) (Code.option s (.atom .no) r)) ?_) ?_
  · simp only [Micro.Atom.time];omega
  intro x
  unfold seekPair
  dsimp only [id_eq,both,one]
  split <;> rename_i e <;> rw [e]
  dsimp only
  split <;> rename_i g <;> first | rfl | (rw [g] <;> rfl)

def sourceIndices : Program w 2020 (fun j : Mt =>
    seekPair K w.dia (w.plan.row.key,w.sources,j.y,j.x)) := by
  let p := Program.arg w Mt
  let q := (Read.row w _).pair ((Read.sources w _).pair
    ((p.on .mail_y).pair (p.on .mail_x)))
  exact Program.cap (q.seq (.iLoop w 1950 (seekPairCode K w.dia))) (by decide)

def buildSource : Option (I × I) → MM.Result (Rp)
  | none => ⟨.loss ∅,test1+formNode 0+formNode 1+produce 1⟩
  | some (i,j) =>
    ⟨.win (.base i j),test1+fields 3+formNode 2+formNode 1+produce 1⟩

theorem buildSource_value (o : Arms.Dag.Order I) (S : Finset I) (x y : I → K) :
    (buildSource (seekPair K o.axis (o.key,S,x,y))).value = source o S x y := by
  unfold seekPair source
  have v : both K o.axis (o.key,S,x,y) = o.last S (Route.offer x) (Route.offer y) := rfl
  rw [v]
  cases o.last S (Route.offer x) (Route.offer y) with
  | none => rfl
  | some i =>
    have w (x y : I → K) :
        (buildSource ((one K o.axis (o.key,S,later x y i)).map (fun j => (i,j)))).value =
          leaders o S x y i := by
      change (buildSource
        ((o.last S (Route.offer (later x y i)) (Route.offer (later x y i))).map _)).value = _
      unfold leaders
      dsimp only
      split <;> rename_i h <;> rw [h] <;> rfl
    dsimp only [residual]
    split
    · exact w y x
    exact w x y

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
