import FastLDMI.Blocking.Pipe.Scalar.WalkMark

/-! Chronological collection of paid desk strokes. -/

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
local notation "Evt" => DeskEvent I X K

def markRun : Evt → MM.Result (List St)
  | .receive s z =>
    match s.1.2,z.1 with
    | .idle _ _,.item j fresh =>
      ⟨[.issue j fresh],readNode 2+fields 3+2*test1+fields 2+formNode 2+push1+produce 1⟩
    | _,_ => ⟨[],readNode 2+fields 3+2*test1+formNode 0+produce 1⟩
  | .send s _ =>
    let t := strokeWork (w.granted s.1.1) s.2.2 s.1.2
    ⟨t.value,readNode 2+fields 6+readNode 7+callWith 3+t.cost+produce 1⟩

theorem markRun_value (ev : Evt) :
    (markRun w ev).value = paidMark w ev := by
  cases ev with
  | receive s z =>
    simp only [markRun,paidMark];cases s.1.2 <;> cases z.1 <;> rfl
  | send => simp only [markRun,paidMark,strokeWork_value]

theorem markRun_cost (ev : Evt) :
    (markRun w ev).cost ≤ 4300*w.size := by
  have p := w.positive
  cases ev with
  | receive => simp only [markRun];split <;> scalar_charges
  | send s _ =>
    have k := strokeWork_cost (w.granted s.1.1) s.2.2 s.1.2
    change _ ≤ 4210*w.size at k
    simp only [markRun];scalar_charges

theorem paidMark_length (ev : Evt) : (paidMark w ev).length ≤ 1 := by
  cases ev with
  | receive s z => simp only [paidMark];cases s.1.2 <;> cases z.1 <;> simp [takeIn,paidStroke,giveOut]
  | send s _ => simp only [paidMark];cases s.1.2 <;> simp [takeIn,paidStroke,giveOut]

def emitMark (rest : List St) : List St → MM.Result (List St)
  | [] => ⟨rest,test1+produce 1⟩
  | x::_ => ⟨x::rest,test1+fetch1+push1+produce 1⟩

def collectLoop : List Evt → MM.Result (List St)
  | [] => ⟨[],test1+produce 1⟩
  | x::xs =>
    let t := markRun w x
    let r := collectLoop xs
    let k := emitMark r.value t.value
    ⟨k.value,test1+fields 2+callWith 2+t.cost+callWith 2+r.cost+callWith 2+k.cost+produce 1⟩

theorem collectLoop_value (xs : List Evt) :
    (collectLoop w xs).value = xs.flatMap (paidMark w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have k := paidMark_length w x
    simp only [collectLoop,markRun_value,ih,List.flatMap_cons]
    generalize paidMark w x = ms at k ⊢
    cases ms with
    | nil => rfl
    | cons y ys =>
      have h : ys = [] := by
        cases ys with
        | nil => rfl
        | cons => simp_all only [List.length_cons];omega
      subst ys;rfl

theorem collectLoop_size (xs : List Evt) :
    (xs.flatMap (paidMark w)).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have k := paidMark_length w x
    omega

theorem collectLoop_cost (xs : List Evt) :
    (collectLoop w xs).cost ≤ xs.length*(4360*w.size)+4 := by
  induction xs with
  | nil => simp only [collectLoop];scalar_charges
  | cons x xs ih =>
    have p := w.positive
    have k := markRun_cost w x
    simp only [collectLoop,List.length_cons,Nat.add_mul,one_mul,emitMark]
    split <;> scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
