import FastLDMI.Blocking.Pipe.Scalar.PathAllowance

/-! Deterministic stack interpretation of the Polish DFS prefix. The valid predicate makes cut and resume exclusive, by the parsed child bit. -/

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
namespace Control
def descendPath := tokenRead 2 + readNode 2 + callWith 2 + fields 2 + test1
def pathClose := callWith 3 + produce 2
end Control

def pathMachine : PathLog I X K → Bk → MM.Result (Pair)
  | .leaf e r,m =>
    let a := pathReply w m e r
    ⟨a.value,tokenRead 2 + test1 + callWith 2 + a.cost + produce 2⟩
  | .cut _ i _ d,m =>
    let t := pathMachine d m
    let v := pathRise w i t.value
    ⟨v.value,descendPath+t.cost+callWith 2+v.cost+produce 2⟩
  | .resume e _ a d n,m =>
    let t := pathMachine d m
    let v := pathResume w t.value.1 a e
    let r := pathMachine n v.value
    ⟨r.value,descendPath+t.cost+callWith 3+v.cost+callWith 2+r.cost+produce 2⟩

theorem pathMachine_value (d : PathLog I X K) (v : Bk) :
    viewPath w (pathMachine w d v).value = d.eval w.live w.plan.ord (CacheBook.read w v) := by
  induction d generalizing v with
  | leaf => exact pathReply_value ..
  | cut a i b d ih =>
    simp only [pathMachine,pathRise_value,ih,PathLog.eval]
  | resume e i a d n ih jh =>
    simp only [pathMachine,jh,pathResume_value,PathLog.eval]
    have k := congrArg Prod.fst (ih v)
    change CacheBook.read w (pathMachine w d v).value.1 = _ at k
    rw [k]

theorem pathMachine_cost (d : PathLog I X K) (v : Bk) :
    (pathMachine w d v).cost ≤ d.strokes.length*(2000*w.size) := by
  have p := w.positive
  induction d generalizing v with
  | leaf e r =>
    have h := pathReply_cost w v e r
    simp only [pathMachine,PathLog.strokes,List.length_singleton,one_mul];scalar_charges
  | cut e i a d ih =>
    have h := pathRise_cost w i (pathMachine w d v).value
    specialize ih v
    simp only [pathMachine,PathLog.strokes,List.length_cons,Nat.add_mul,one_mul,descendPath]
    scalar_charges
  | resume e i a d n ih jh =>
    have h := pathResume_cost w (pathMachine w d v).value.1 a e
    specialize ih v
    specialize jh (pathResume w (pathMachine w d v).value.1 a e).value
    simp only [pathMachine,PathLog.strokes,List.length_cons,List.length_append,
      Nat.add_mul,one_mul,descendPath]
    scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
