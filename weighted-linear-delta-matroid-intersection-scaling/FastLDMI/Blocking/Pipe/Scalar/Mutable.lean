import FastLDMI.Blocking.Pipe.Scalar.LoanPay

/-! Conditional fresh storage and interning of a fixed screen. -/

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
def storeFresh (v : Bk) (write : Option (X × (I → K))) : MM.Result (Bk) :=
  match write with
  | none => ⟨v,test1+produce 1⟩
  | some (e,x) =>
    let t := (newMemo w).run (v,e,x)
    ⟨t.value,readNode 2+callWith 3+t.cost+produce 1⟩

def borrow (v : Bk) (f : Fd) : MM.Result (Bk) :=
  match f.loan with
  | none => ⟨v,fetch1+test1+produce 1⟩
  | some (e,_) =>
    let t := (newMemo w).run (v,e,f.value)
    ⟨t.value,fields 2+readNode 2+callWith 3+t.cost+produce 1⟩

theorem storeFresh_value (v : Bk) (write : Option (X × (I → K))) :
    CacheBook.read w (storeFresh w v write).value = insertFresh (CacheBook.read w v) write := by
  rcases write with _|⟨e,x⟩ <;> simp [storeFresh,insertFresh]

theorem borrow_value (v : Bk) (f : Fd) :
    CacheBook.read w (borrow w v f).value = f.load (CacheBook.read w v) := by
  unfold borrow ForkData.load
  rcases f.loan with _|⟨e,x⟩ <;> simp

theorem storeFresh_cost (v : Bk) (write : Option (X × (I → K))) :
    (storeFresh w v write).cost ≤ 800*w.size := by
  have p := w.positive
  rcases write with _|⟨e,x⟩
  · simp only [storeFresh];scalar_charges
  have h := (newMemo w).run_time (v,e,x)
  simp only [storeFresh];scalar_charges

theorem borrow_cost (v : Bk) (f : Fd) : (borrow w v f).cost ≤ 800*w.size := by
  have p := w.positive
  unfold borrow
  rcases f.loan with _|⟨e,x⟩
  · scalar_charges
  have h := (newMemo w).run_time (v,e,f.value)
  scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
