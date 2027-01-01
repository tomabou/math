import FastLDMI.Blocking.Pipe.Scalar.PacketMachine

/-! The packet clock uses the processed prefix only. -/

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
theorem packetMachine_value (p : Pk) (v : PhysicalState I X K) :
    asAnswer w (packetMachine w p v).value =
      p.eval w.matrix w.T w.live w.plan.ord (asState w v) := by
  cases p with
  | skip j =>
    simp only [packetMachine,asAnswer,asState,PacketLog.eval,Program.value]
    change ((CacheBook.read w (CacheBook.receive v.1 j),v.2),Reply.loss
      ((CacheBook.read w (CacheBook.receive v.1 j)).hold j.b)) = _
    rw [CacheBook.read_receive]
  | play j d =>
    simp only [packetMachine,recolorAnswer_value,duelMachine_value,Program.value,
      CacheBook.read_receive,PacketLog.eval,asState]

theorem packetMachine_cost (p : Pk) (v : PhysicalState I X K) :
    (packetMachine w p v).cost ≤ p.strokes.length*(7000*w.size) := by
  have k := w.positive
  cases p with
  | skip j =>
    have a := (readPacket w).run_time (v.1,j)
    have r := (materializeMask w).run_time (((readPacket w).run (v.1,j)).value,j.b)
    simp only [packetMachine,PacketLog.strokes,List.length_singleton,one_mul];scalar_charges
  | play j d =>
    have a := (readPacket w).run_time (v.1,j)
    have r := duelMachine_cost w v.2 d ((readPacket w).run (v.1,j)).value (∅,∅)
    have y := recolorAnswer_cost w v.2
      (duelMachine w v.2 d ((readPacket w).run (v.1,j)).value (∅,∅)).value
    simp only [packetMachine,PacketLog.strokes,List.length_cons,Nat.add_mul,one_mul]
    scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
