import FastLDMI.Blocking.Pipe.Scalar.ReadReplies

/-! Parse a desk transcript and reinsert the decisions that did not visit a child. -/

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
variable {D : Type} {hs : List (Finset I)} {rs ys : List (Reply I K)}
local notation "Res" => Resolution D I K
local notation "Bids" => List (Bid D I K)
local notation "Doss" => Dossier I X K
local notation "Data" => List (BidEvent I X K D) × Doss
local notation "Layer" => Digest I X K

def layerStep (d : Layer) (ps : List Pk) :=
  let a := collectLoop w d.2
  let b := packetList w ps
  let c := restoreMissing d.1 b.value
  MM.Result.mk c.value (fields 2+callWith 2+a.cost+fields 2+callWith 3+b.cost+
    callWith 2+c.cost+produce 1)

def LayerRun (d : Layer) (rs : List Rp) (u : MM.Result (List Rp)) :=
  ∃ ps, Reading (collectLoop w d.2).value rs ps ∧ u = layerStep w d ps

namespace LayerRun
variable {w} {d : Digest I X K} {u z : MM.Result (List (Reply I K))}

theorem unique (h : LayerRun w d rs u) (k : LayerRun w d rs z) : u = z := by
  obtain ⟨_,h,rfl⟩ := h
  obtain ⟨_,k,rfl⟩ := k
  rw [h.unique k]

theorem completes (l : LayerAnswer w d rs ys) : ∃ t, LayerRun w d rs t ∧ t.value = ys := by
  obtain ⟨ps,h,rfl⟩ := l
  refine ⟨_,⟨ps,by rw [collectLoop_value];exact h,rfl⟩,?_⟩
  simp only [layerStep,packetList_value,restoreMissing_value]

theorem cost (h : LayerRun w d rs u) :
    u.cost ≤ (d.1.length+d.2.length)*(12000*w.size)+75 := by
  obtain ⟨ps,k,rfl⟩ := h
  have p := w.positive
  have y := packetList_cost w ps
  rw [k.strokes,collectLoop_value] at y
  have a := collectLoop_cost w d.2
  have b := Nat.mul_le_mul_right (7030*w.size) (collectLoop_size w d.2)
  have c := restoreMissing_cost d.1 (packetList w ps).value
  have s := Nat.mul_le_mul_left d.1.length (show 50 ≤ 12000*w.size by omega)
  have e := Nat.mul_le_mul_left d.2.length
    (show 4360*w.size+7030*w.size ≤ 12000*w.size by omega)
  rw [Nat.mul_add] at e
  rw [Nat.add_mul]
  simp only [layerStep];scalar_charges

end LayerRun

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
