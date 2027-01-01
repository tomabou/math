import FastLDMI.Blocking.Pipe.Scalar.SourceIndices

/-! Reproduce lower replies from the final row of events. -/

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
def sourceRun (j : Mt) : MM.Result (Rp) :=
  let t := (sourceIndices w).run j
  let u := buildSource t.value
  ⟨u.value, callWith 1+t.cost+callWith 1+u.cost+produce 1⟩

theorem sourceRun_value (j : Mt) :
    (sourceRun w j).value = source w.plan.row w.sources j.y j.x :=
  buildSource_value w.plan.row w.sources j.y j.x

theorem sourceRun_cost (j : Mt) : (sourceRun w j).cost ≤ 2070*w.size := by
  have p := w.positive
  have h := (sourceIndices w).run_time j
  simp only [sourceRun,buildSource];split <;> scalar_charges

def sourceLoop : List (SourceEvent I X K) → MM.Result (List Rp)
  | [] => ⟨[],test1+produce 1⟩
  | .send .. :: es =>
    let u := sourceLoop es
    ⟨u.value,test1+fields 2+test1+callWith 1+u.cost+produce 1⟩
  | .receive _ j :: es =>
    let t := sourceRun w j
    let u := sourceLoop es
    ⟨t.value::u.value,test1+fields 2+readNode 2+callWith 1+t.cost+callWith 1+u.cost+
      push1+produce 1⟩

theorem sourceLoop_value (es : List (SourceEvent I X K)) :
    (sourceLoop w es).value = sourceQueue w.plan.row w.sources (es.filterMap inputOf) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [sourceLoop,sourceRun_value,ih,List.filterMap_cons,inputOf,
      sourceQueue,List.map_cons]

theorem sourceLoop_cost (es : List (SourceEvent I X K)) :
    (sourceLoop w es).cost ≤ es.length*(2100*w.size)+4 := by
  have p := w.positive
  induction es with
  | nil => simp only [sourceLoop];scalar_charges
  | cons e es ih =>
    cases e with
    | send => simp only [sourceLoop,List.length_cons,Nat.add_mul,one_mul];scalar_charges
    | receive _ j =>
      have h := sourceRun_cost w j
      simp only [sourceLoop,List.length_cons,Nat.add_mul,one_mul];scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
