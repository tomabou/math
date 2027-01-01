import FastLDMI.Blocking.Pipe.Scalar.Mutable

/-! A first-call pivot records only the address of the original row. Its entries are accessed later when materializing a reconstruction plan. -/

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
def firstSides (ψ : I → I) (f : Fd) (s : Si) : MM.Result (Si) :=
  let t := (maskCode w).run (ψ,f.k)
  let u : Si := match f.kind with
    | .stay true => (t.value,s.2)
    | .stay false => (s.2,t.value)
    | _ => (∅,t.value)
  ⟨u,fields 2 + callWith 2+t.cost+readNode 1+test1+fetch1+produce 2⟩

def liftMachine (ψ : I → I) (f : Fd) (j : Pick) : MM.Result (Pick) :=
  match j.2 with
  | .loss _ => ⟨j,readNode 2+produce 2⟩
  | .win p =>
    let t := (maskCode w).run (ψ,f.k)
    let q := Plan.add f.k (.put t.value w.live (w.matrix f.k) p)
    ⟨(j.1,.win q),readNode 2+fields 2+callWith 2+t.cost+fields 2+formPlan+formNode 1+produce 2⟩

theorem firstSides_value (ψ : I → I) (f : Fd) (s : Si) :
    (firstSides w ψ f s).value = f.first w.T ψ s := by
  unfold firstSides ForkData.first
  cases f.kind <;> rfl

theorem firstSides_cost (ψ : I → I) (f : Fd) (s : Si) :
    (firstSides w ψ f s).cost ≤ 200*w.size := by
  have p := w.positive
  have h := (maskCode w).run_time (ψ,f.k)
  simp only [firstSides];scalar_charges

theorem liftMachine_value (ψ : I → I) (f : Fd) (j : Pick) :
    viewPick w (liftMachine w ψ f j).value = f.lift w.matrix w.T w.live ψ (viewPick w j) := by
  rcases j with ⟨_,_|_⟩ <;> rfl

theorem liftMachine_cost (ψ : I → I) (f : Fd) (j : Pick) :
    (liftMachine w ψ f j).cost ≤ 240*w.size := by
  have p := w.positive
  have h := (maskCode w).run_time (ψ,f.k)
  unfold liftMachine
  split <;> scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
