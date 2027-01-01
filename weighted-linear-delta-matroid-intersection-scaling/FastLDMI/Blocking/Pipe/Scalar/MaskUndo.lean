import FastLDMI.Blocking.Pipe.Scalar.MaskAction

/-! Right-branch normalization and failure mask union. A put node stores its row as a reference without inspecting that row. -/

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
def suppress (U : Finset I) (j : Pick) : MM.Result (Pick) :=
  match j.2 with
  | .win _ => ⟨j,readNode 2 + produce 2⟩
  | .loss W =>
    let t := (unionCode w).run (U,W)
    ⟨(j.1,.loss t.value),readNode 2+callWith 2+t.cost+formNode 1+produce 2⟩

def repair (U : Finset I) (x : I → K) (j : Pick) : MM.Result (Pick) :=
  match j.2 with
  | .win p => ⟨(j.1,.win (.put U w.live x p)),readNode 2+fetch1+formNode 4+formNode 1+produce 2⟩
  | .loss W =>
    let t := (unionCode w).run (U,W)
    ⟨(j.1,.loss t.value),readNode 2+callWith 2+t.cost+formNode 1+produce 2⟩

theorem suppress_value (U : Finset I) (j : Pick) :
    viewPick w (suppress w U j).value = ((viewPick w j).1,unmask U (viewPick w j).2) := by
  rcases j with ⟨_,_|_⟩ <;> rfl

theorem repair_value (U : Finset I) (x : I → K) (j : Pick) :
    viewPick w (repair w U x j).value = ((viewPick w j).1,revise w.live U x (viewPick w j).2) := by
  rcases j with ⟨_,_|_⟩ <;> rfl

theorem suppress_cost (U : Finset I) (j : Pick) :
    (suppress w U j).cost ≤ 150*w.size := by
  have p := w.positive
  rcases j with ⟨v,W|π⟩
  · have h := (unionCode w).run_time (U,W)
    simp only [suppress];scalar_charges
  simp only [suppress];scalar_charges

theorem repair_cost (U : Finset I) (x : I → K) (j : Pick) :
    (repair w U x j).cost ≤ 150*w.size := by
  have p := w.positive
  rcases j with ⟨v,W|π⟩
  · have h := (unionCode w).run_time (U,W)
    simp only [repair];scalar_charges
  simp only [repair];scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
