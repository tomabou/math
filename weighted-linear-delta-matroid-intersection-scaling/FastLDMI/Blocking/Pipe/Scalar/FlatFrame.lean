import FastLDMI.Blocking.Pipe.Scalar.LeftMachine

/-! Returning from the flat leaf with the required right mask. -/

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
def closeFlat (b : X) (s : Si) (u : Option (X × (I → K))) (v : Pair) :
    MM.Result (Pick) :=
  let a := prompt w b v
  if u.isSome then
    let t := suppress w s.2 a.value
    ⟨t.value,callWith 2+a.cost+test1+fetch1+callWith 2+t.cost+produce 2⟩
  else ⟨a.value,callWith 2+a.cost+test1+produce 2⟩

def frameFlat (b : X) (s : Si) (u : Option (X × (I → K))) (d : FlatLog I X K) (v : Bk) :
    MM.Result (Pick) :=
  let t := storeFresh w v u
  let a := flatMachine w d t.value
  let r := closeFlat w b s u a.value
  ⟨r.value,callWith 2+t.cost+callWith 2+a.cost+callWith 4+r.cost+produce 2⟩

theorem closeFlat_value (b : X) (s : Si) (u : Option (X × (I → K))) (v : Pair) :
    viewPick w (closeFlat w b s u v).value = Choice.flat b s u (viewPath w v) := by
  cases u <;> simp [closeFlat,suppress_value,prompt_value,Choice.flat,Choice.path]

theorem closeFlat_cost (b : X) (s : Si) (u : Option (X × (I → K))) (v : Pair) :
    (closeFlat w b s u v).cost ≤ 480*w.size := by
  have p := w.positive
  have h := prompt_cost w b v
  have a := suppress_cost w s.2 (prompt w b v).value
  unfold closeFlat
  dsimp only
  split <;> scalar_charges

theorem frameFlat_value (b : X) (s : Si) (u : Option (X × (I → K))) (d : FlatLog I X K) (v : Bk) :
    viewPick w (frameFlat w b s u d v).value =
      Choice.flat b s u (d.eval w.live w.plan.ord (insertFresh (CacheBook.read w v) u)) := by
  simp only [frameFlat,closeFlat_value,flatMachine_value,storeFresh_value]

theorem frameFlat_cost (b : X) (s : Si) (u : Option (X × (I → K))) (d : FlatLog I X K) (v : Bk) :
    (frameFlat w b s u d v).cost ≤ d.strokes.length*(2000*w.size) + 5650*w.size := by
  have p := w.positive
  have a := storeFresh_cost w v u
  have t := flatMachine_cost w d (storeFresh w v u).value
  have h := closeFlat_cost w b s u (flatMachine w d (storeFresh w v u).value).value
  simp only [frameFlat];scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
