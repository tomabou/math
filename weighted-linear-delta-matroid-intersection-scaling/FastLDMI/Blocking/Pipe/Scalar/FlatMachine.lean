import FastLDMI.Blocking.Pipe.Scalar.PathUnwind

/-! Flat certificate interpreter. The choice of a zero or a nonzero slope is the saved decision bit. -/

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
def loadFresh (v : Bk) (b e : X) (x : I → K) (z : Bool) : MM.Result (Bk) :=
  let t := (newMemo w).run (v,e,x)
  if z then
    let r := (linkCells w).run (t.value,e,b,∅)
    ⟨r.value,callWith 3+t.cost+test1+fetch1+callWith 4+r.cost+produce 1⟩
  else ⟨t.value,callWith 3+t.cost+test1+produce 1⟩

theorem loadFresh_value (v : Bk) (b e : X) (x : I → K) (z : Bool) :
    CacheBook.read w (loadFresh w v b e x z).value =
      FlatLog.loaded (CacheBook.read w v) b e x z := by
  cases z <;> simp [loadFresh,FlatLog.loaded]

theorem loadFresh_cost (v : Bk) (b e : X) (x : I → K) (z : Bool) :
    (loadFresh w v b e x z).cost ≤ 2350*w.size := by
  have p := w.positive
  have h := (newMemo w).run_time (v,e,x)
  have m := (linkCells w).run_time (((newMemo w).run (v,e,x)).value,e,b,∅)
  unfold loadFresh;dsimp only;split <;> scalar_charges

def flatMachine : FlatLog I X K → Bk → MM.Result (Pair)
  | .stop a b,v =>
    let r := (linkCells w).run (v,a,b,∅)
    ⟨(r.value,none),tokenRead 3+test1+fetch1+callWith 4+r.cost+formNode 0+produce 2⟩
  | .lift a b e x z d,v =>
    let t := loadFresh w v b e x z
    let r := submitMachine w a e d t.value
    let u := pathJoin w a b e r.value
    ⟨u.value,tokenRead 3+readNode 3+callWith 5+t.cost+callWith 4+r.cost+
      callWith 4+u.cost+produce 2⟩

theorem flatMachine_value (d : FlatLog I X K) (v : Bk) :
    viewPath w (flatMachine w d v).value =
      d.eval w.live w.plan.ord (CacheBook.read w v) := by
  cases d with
  | stop => simp only [flatMachine,viewPath,FlatLog.eval,Program.value,CacheBook.read_connect]
  | lift => simp only [flatMachine,pathJoin_value,submitMachine_value,loadFresh_value,FlatLog.eval]

theorem flatMachine_cost (d : FlatLog I X K) (v : Bk) :
    (flatMachine w d v).cost ≤ d.strokes.length*(2000*w.size) + 4300*w.size := by
  have p := w.positive
  cases d with
  | stop a b =>
    have h := (linkCells w).run_time (v,a,b,∅)
    simp only [flatMachine];scalar_charges
  | lift a b e x z d =>
    have h := loadFresh_cost w v b e x z
    have g := submitMachine_cost w a e d (loadFresh w v b e x z).value
    have j := pathJoin_cost w a b e (submitMachine w a e d (loadFresh w v b e x z).value).value
    simp only [flatMachine,FlatLog.strokes,List.length_cons,Nat.add_mul,one_mul];scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
