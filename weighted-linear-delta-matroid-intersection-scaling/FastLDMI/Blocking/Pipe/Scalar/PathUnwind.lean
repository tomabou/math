import FastLDMI.Blocking.Pipe.Scalar.PathMachine

/-! Cost and value for the remaining return frames. -/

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
def submitMachine (a e : X) (d : PathLog I X K) (v : Bk) : MM.Result (Pair) :=
  let p := pathMachine w d v
  let l := pathJoin w a e e p.value
  ⟨l.value,callWith 2+p.cost+callWith 4+l.cost+produce 2⟩

def relayMachine (a b i j : X) (d : PathLog I X K) (v : Bk) : MM.Result (Pair) :=
  let p := submitMachine w i j d v
  let l := pathWrap w a p.value
  let r := pathWrap w b l.value
  ⟨r.value,callWith 4+p.cost+callWith 2+l.cost+callWith 2+r.cost+produce 2⟩

theorem submitMachine_value (a e : X) (d : PathLog I X K) (v : Bk) :
    viewPath w (submitMachine w a e d v).value = d.submit w.live w.plan.ord a e
      (CacheBook.read w v) := by
  simp only [submitMachine,pathJoin_value,pathMachine_value,PathLog.submit]

theorem relayMachine_value (a b i j : X) (d : PathLog I X K) (v : Bk) :
    viewPath w (relayMachine w a b i j d v).value = d.relay w.live w.plan.ord a b i j
      (CacheBook.read w v) := by
  simp only [relayMachine,pathWrap_value,submitMachine_value,PathLog.relay]

theorem submitMachine_cost (a e : X) (d : PathLog I X K) (v : Bk) :
    (submitMachine w a e d v).cost ≤ d.strokes.length*(2000*w.size) + 1900*w.size := by
  have p := w.positive
  have m := pathMachine_cost w d v
  have h := pathJoin_cost w a e e (pathMachine w d v).value
  simp only [submitMachine];scalar_charges

theorem relayMachine_cost (a b i j : X) (d : PathLog I X K) (v : Bk) :
    (relayMachine w a b i j d v).cost ≤ d.strokes.length*(2000*w.size) + 2600*w.size := by
  have p := w.positive
  have m := submitMachine_cost w i j d v
  have h := pathWrap_cost w a (submitMachine w i j d v).value
  have k := pathWrap_cost w b (pathWrap w a (submitMachine w i j d v).value).value
  simp only [relayMachine];scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
