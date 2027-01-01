import FastLDMI.Blocking.Pipe.Scalar.DuelAllowance

/-! Interpret one packet, including repainting the true labels after an activated failure. -/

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
abbrev PhysicalState (I X K : Type) := CacheBook I X K × (I → I)
abbrev PhysicalAnswer (I X K : Type) := PhysicalState I X K × Reply I K
def asState (r : PhysicalState I X K) : RecordState I X K := (CacheBook.read w r.1,r.2)
def asAnswer (r : PhysicalAnswer I X K) := (asState w r.1,r.2)

def recolorAnswer (ψ : I → I) (j : Pick) : MM.Result (PhysicalAnswer I X K) :=
  match j.2 with
  | .win _ => ⟨((j.1,ψ),j.2),readNode 2+pair2+produce 2⟩
  | .loss W =>
    let t := (coalesce w).run (ψ,W)
    ⟨((j.1,t.value),j.2),readNode 2+callWith 2+t.cost+pair2+produce 2⟩

theorem recolorAnswer_value (ψ : I → I) (j : Pick) :
    asAnswer w (recolorAnswer w ψ j).value = PacketLog.repaint w.T ψ (viewPick w j) := by
  rcases j with ⟨_,_|_⟩ <;> rfl

theorem recolorAnswer_cost (ψ : I → I) (j : Pick) :
    (recolorAnswer w ψ j).cost ≤ 700*w.size := by
  have p := w.positive
  rcases j with ⟨v,W|π⟩
  · have h := (coalesce w).run_time (ψ,W)
    simp only [recolorAnswer];scalar_charges
  simp only [recolorAnswer];scalar_charges

def packetMachine : Pk → PhysicalState I X K → MM.Result (PhysicalAnswer I X K)
  | .skip j,m =>
    let t := (readPacket w).run (m.1,j)
    let r := (materializeMask w).run (t.value,j.b)
    ⟨((t.value,m.2),.loss r.value),
      tokenRead 2+test1+callWith 2+t.cost+fetch1+callWith 2+r.cost+pair2+formNode 1+produce 2⟩
  | .play j d,m =>
    let t := (readPacket w).run (m.1,j)
    let r := duelMachine w m.2 d t.value (∅,∅)
    let y := recolorAnswer w m.2 r.value
    ⟨y.value,tokenRead 2+test1+callWith 2+t.cost+fields 2+pair2+callWith 4+r.cost+
      callWith 2+y.cost+produce 2⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
