import FastLDMI.Blocking.Pipe.Scalar.FlatMachine

/-! Loss answers retrieve the current mask and merge the two endpoints. Successful answers preserve that book. -/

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
def prompt (b : X) (z : Pair) : MM.Result (Pick) :=
  match z.2 with
  | some p => ⟨(z.1,.win p),readNode 2+formNode 1+produce 2⟩
  | none =>
    let v := (materializeMask w).run (z.1,b)
    ⟨(z.1,.loss v.value),readNode 2+callWith 2+v.cost+formNode 1+produce 2⟩

def connectPick (a b : X) (j : Pick) : MM.Result (Pick) :=
  match j.2 with
  | .win _ => ⟨j,readNode 2 + produce 2⟩
  | .loss W =>
    let t := (linkCells w).run (j.1,a,b,W)
    ⟨(t.value,j.2),readNode 2+callWith 4+t.cost+produce 2⟩

def sealMachine (ψ : I → I) (a b : X) (s : Si) (j : Pick) : MM.Result (Pick) :=
  match j.2 with
  | .win _ => ⟨j,readNode 2 + produce 2⟩
  | .loss W =>
    let t := (clusterCode w).run (ψ,s,W)
    let r := (linkCells w).run (j.1,a,b,t.value)
    ⟨(r.value,.loss t.value),readNode 2+callWith 3+t.cost+callWith 4+r.cost+formNode 1+produce 2⟩

theorem prompt_value (b : X) (z : Pair) :
    viewPick w (prompt w b z).value = Choice.path b (viewPath w z) := by
  rcases z with ⟨_,_|_⟩ <;> rfl

theorem connectPick_value (a b : X) (j : Pick) :
    viewPick w (connectPick w a b j).value = Choice.attach a b (viewPick w j) := by
  rcases j with ⟨_,_|_⟩ <;>
    simp only [viewPick,connectPick,Choice.attach,Program.value,CacheBook.read_connect]

theorem sealMachine_value (ψ : I → I) (a b : X) (s : Si) (j : Pick) :
    viewPick w (sealMachine w ψ a b s j).value = Choice.seal w.T ψ a b s (viewPick w j) := by
  rcases j with ⟨_,_|_⟩ <;>
    simp only [viewPick,sealMachine,Choice.seal,cover,Choice.attach,Program.value,
      CacheBook.read_connect]


theorem prompt_cost (b : X) (z : Pair) : (prompt w b z).cost ≤ 280*w.size := by
  have p := w.positive
  have q := (materializeMask w).run_time (z.1,b)
  unfold prompt;split <;> scalar_charges

theorem connectPick_cost (a b : X) (j : Pick) :
    (connectPick w a b j).cost ≤ 1600*w.size := by
  have p := w.positive
  rcases j with ⟨v,W|π⟩
  · have h := (linkCells w).run_time (v,a,b,W)
    simp only [connectPick];scalar_charges
  simp only [connectPick];scalar_charges

theorem sealMachine_cost (ψ : I → I) (a b : X) (s : Si) (j : Pick) :
    (sealMachine w ψ a b s j).cost ≤ 2050*w.size := by
  have p := w.positive
  rcases j with ⟨v,W|π⟩
  · have h := (clusterCode w).run_time (ψ,s,W)
    have g := (linkCells w).run_time (v,a,b,((clusterCode w).run (ψ,s,W)).value)
    simp only [sealMachine];scalar_charges
  simp only [sealMachine];scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
