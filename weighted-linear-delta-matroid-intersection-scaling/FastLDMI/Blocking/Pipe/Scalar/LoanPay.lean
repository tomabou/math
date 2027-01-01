import FastLDMI.Blocking.Pipe.Scalar.MaskUndo

/-! Unwinding a right branch. Only a recorded loan causes the final link instruction. -/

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
def includeRight (kind : ForkKind) (s : Si) (j : Pick) : MM.Result (Pick) :=
  match kind with
  | .top => ⟨j,test1+produce 2⟩
  | _ =>
    let t := suppress w s.2 j
    ⟨t.value,test1+fetch1+callWith 2+t.cost+produce 2⟩

def loanEnd (l : Option (X × X)) (j : Pick) : MM.Result (Pick) :=
  match l with
  | none => ⟨j,test1+produce 2⟩
  | some (a,b) =>
    let t := connectPick w a b j
    ⟨t.value,readNode 2+callWith 3+t.cost+produce 2⟩

def unwindMachine (f : Fd) (s : Si) (W : Finset I) (j : Pick) : MM.Result (Pick) :=
  let t := repair w W f.value j
  let y := includeRight w f.kind s t.value
  let z := loanEnd w f.loan y.value
  ⟨z.value,fields 3+callWith 3+t.cost+callWith 3+y.cost+callWith 2+z.cost+produce 2⟩

theorem includeRight_cost (kind : ForkKind) (s : Si) (j : Pick) :
    (includeRight w kind s j).cost ≤ 180*w.size := by
  have p := w.positive
  have h := suppress_cost w s.2 j
  cases kind <;> simp only [includeRight] <;> scalar_charges

theorem loanEnd_cost (l : Option (X × X)) (j : Pick) :
    (loanEnd w l j).cost ≤ 1650*w.size := by
  have p := w.positive
  rcases l with _|⟨a,b⟩
  · simp only [loanEnd];scalar_charges
  have h := connectPick_cost w a b j
  simp only [loanEnd];scalar_charges

theorem unwindMachine_value (f : Fd) (s : Si) (W : Finset I) (j : Pick) :
    viewPick w (unwindMachine w f s W j).value =
      f.unwind w.live s W (viewPick w j) := by
  unfold unwindMachine ForkData.unwind
  cases f.kind <;> cases f.loan <;>
    simp only [includeRight,loanEnd,connectPick_value,suppress_value,repair_value]

theorem unwindMachine_cost (f : Fd) (s : Si) (W : Finset I) (j : Pick) :
    (unwindMachine w f s W j).cost ≤ 2050*w.size := by
  have p := w.positive
  have a := repair_cost w W f.value j
  have b := includeRight_cost w f.kind s (repair w W f.value j).value
  have c := loanEnd_cost w f.loan (includeRight w f.kind s (repair w W f.value j).value).value
  simp only [unwindMachine];scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
