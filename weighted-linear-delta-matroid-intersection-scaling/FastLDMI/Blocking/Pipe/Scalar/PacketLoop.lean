import FastLDMI.Blocking.Pipe.Scalar.PacketTime

/-! Chronological packet interpretation. Each output cell is allocated once. -/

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
def packetLoop : List Pk → PhysicalState I X K → MM.Result (List Rp)
  | [],_ => ⟨[],test1+produce 1⟩
  | p::ps,v =>
    let t := packetMachine w p v
    let u := packetLoop ps t.value.1
    ⟨t.value.2::u.value,test1+fields 2+callWith 2+t.cost+fields 2+callWith 2+u.cost+
      push1+produce 1⟩

theorem packetLoop_value (ps : List Pk) (v : PhysicalState I X K) :
    (packetLoop w ps v).value = (runPackets w.matrix w.T w.live w.plan.ord ps (asState w v)).2 := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    have a := packetMachine_value w p v
    simp only [packetLoop,runPackets,← a,asAnswer,ih]

theorem packetLoop_cost (ps : List Pk) (v : PhysicalState I X K) :
    (packetLoop w ps v).cost ≤
      (ps.flatMap PacketLog.strokes).length*(7000*w.size) + 30*ps.length+4 := by
  induction ps generalizing v with
  | nil => simp only [packetLoop];scalar_charges
  | cons p ps ih =>
    have a := packetMachine_cost w p v
    specialize ih (packetMachine w p v).value.1
    simp only [packetLoop,List.flatMap_cons,List.length_cons,List.length_append,Nat.add_mul]
    scalar_charges

theorem packetLoop_size (ps : List Pk) :
    ps.length ≤ (ps.flatMap PacketLog.strokes).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have h : 1 ≤ p.strokes.length := by cases p <;> simp [PacketLog.strokes]
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

def packetList (ps : List Pk) := packetLoop w ps (CacheBook.start w,w.plan.base)

theorem packetList_value (ps : List Pk) :
    (packetList w ps).value = (readPackets w ps).2 := by
  rw [packetList,packetLoop_value]
  simp only [asState,CacheBook.read_start]
  rfl

theorem packetList_cost (ps : List Pk) :
    (packetList w ps).cost ≤ (ps.flatMap PacketLog.strokes).length*(7030*w.size) + 4 := by
  have p := w.positive
  have h := packetLoop_cost w ps (CacheBook.start w,w.plan.base)
  have s := packetLoop_size ps
  have k := Nat.mul_le_mul_left (ps.flatMap PacketLog.strokes).length
    (show 30 ≤ 30*w.size by omega)
  rw [show 7030 = 7000+30 by decide, Nat.add_mul,Nat.mul_add]
  unfold packetList
  rw [Nat.mul_comm _ 30] at k
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
