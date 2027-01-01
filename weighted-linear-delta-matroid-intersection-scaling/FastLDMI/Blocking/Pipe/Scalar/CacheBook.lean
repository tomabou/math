import FastLDMI.Blocking.Pipe.Scalar.ReplayCorrect

/-! A row of masks starts as an address in the base partition. Only an actual hold expands such a row. This avoids initializing a quadratic table at each slab. -/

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

abbrev CacheBook (I X K : Type) := Memo X I K × (X → Option I)

namespace CacheBook
variable (m : CacheBook I X K)

def start := (strip (w.plan.baseTable w.T w.matrix),frozen w.plan)

def mask (a : X) : Finset I :=
  match m.2 a with
  | none => m.1.mask a
  | some i => fiber w.T w.plan.base i

def read : Memo X I K := {m.1 with mask := mask w m}

def hold (a : X) := mask w m (m.1.key a)

def insert (a : X) (x : I → K) : CacheBook I X K :=
  (m.1.add a x,warm m.2 a)

def admit (a : X) (x : I → K) :=
  if a ∈ m.1.used then m else insert m a x

def receive (j : Pt) := admit (admit m j.a j.x) j.b j.y

def connect (a b : X) (U : Finset I) : CacheBook I X K :=
  let k := m.1.key a
  let o := m.1.key b
  let r := hold w m a ∪ U ∪ hold w m b
  ({m.1 with key := (fun x => if m.1.key x = o then k else m.1.key x), mask := Function.update m.1.mask k r},warm m.2 k)

@[simp] theorem read_start : read w (start w) = w.plan.baseTable w.T w.matrix := by
  unfold read start
  simp only [strip]
  congr 1
  funext a
  simp only [mask,frozen,Machine.baseTable,rowTable]
  by_cases h : ∃ i, w.plan.ord i = a <;> simp [h]

@[simp] theorem read_insert : read w (insert m a x) = (read w m).add a x := by
  unfold read insert
  simp only [Memo.add]
  congr 1
  funext i
  by_cases h : i = a
  · subst i;simp [mask,warm]
  simp [mask,warm,h,Function.update_apply]

@[simp] theorem read_admit :
    read w (admit m a x) = PacketLog.admit (read w m) a x := by
  unfold admit PacketLog.admit
  change _ = if a ∈ m.1.used then _ else _
  split <;> simp

@[simp] theorem read_receive {j : Pt} :
    read w (receive m j) = PacketLog.putPacket (read w m) j := by
  simp [receive,PacketLog.putPacket]

@[simp] theorem read_connect :
    read w (connect w m a b U) = (read w m).link a b U := by
  unfold read connect link
  dsimp only
  congr 1
  funext i
  by_cases h : i = m.1.key a
  · subst i;simp [mask,warm,joined,Memo.hold,hold]
  simp [mask,warm,h]

end CacheBook

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
