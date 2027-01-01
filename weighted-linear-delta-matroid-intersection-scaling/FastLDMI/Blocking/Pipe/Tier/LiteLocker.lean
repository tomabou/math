import FastLDMI.Blocking.Pipe.Tier.LiteSensorSync

/-! Live desk tables. Forward execution carries no masks for the memo equations. Each slot holds a row pointer or a deferred ordinary address. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {rq : Room w.plan.slot} {σ : X → X} {l : Packet I X K} {sl : Lane I K}
    {f₀ : Face I X K} {ctx : TrailB I X K} {h₀ : Hook I X K}
    {M M₁ : ActiveTape X I K} {s₀ : TaskB I X K} {src dst : Cursor I X K}
    {p₀ : Physical I X K} {msg : Mail X I K} {tk : Chit I X K}
    {cell : Shipment I X K} {cold : X → Option I} {ps : List (Option I)}
    {μ : List X} {j₀ : Pulse I (Mail X I K)}
local notation "Pk" => Packet I X K
local notation "Sh" => Shipment I X K
local notation "Ta" => ActiveTape X I K
local notation "Cu" => Cursor I X K
local notation "Mk" => Stroke I X K
local notation "Ml" => Mail X I K
local notation "Tb" => TaskB I X K
local notation "Fa" => Face I X K
local notation "Ps" => List (Option I)

structure Locker {X : Type} [LinearOrder X] {d : Arms.Dag.Order X}
    (q : Room d) (I K : Type) where
  names : Registry q
  used : Finset X
  val : X → I → K
  spare : List X
  child : ℕ

namespace Locker
variable {u₀ : Locker q I K}

def key (u : Locker q I K) := u.names.key
def listed (u : Locker q I K) := u.names.posted
def proxy (u : Locker q I K) (a : X) := u.names.proxy a

structure Stores (u : Locker q I K) (m : Ta) : Prop where
  key : u.key = m.book.key
  listed : u.listed = m.listed
  used : u.used = m.book.used
  val : u.val = m.book.val
  spare : u.spare = m.spare
  child : u.child = m.child

def index (u : Locker q I K) : Memo X I K :=
  ⟨u.used,u.val,u.key,fun _ => ∅⟩

def combine (u : Locker q I K) (a b : X) : Result (Locker q I K) :=
  let y := u.names.combine a b
  ⟨{u with names := y.value},callWith 3+y.cost+localOps 5 0 5⟩

def place (u : Locker q I K) (a : X) (ls : List X) (x : I → K) (z : Bool) :
    Result (Locker q I K) :=
  let y := u.names.insertOne a z
  ⟨⟨y.value,insert a u.used,Function.update u.val a x,ls,u.child⟩,
    callWith 3+y.cost+2*store1+localOps 6 0 5⟩

def admit (u : Locker q I K) (a : X) (x : I → K) : Result (Locker q I K) :=
  if a ∈ u.used then ⟨u,localOps 2 1 0⟩
  else
    let n := u.place a u.spare x false
    ⟨n.value,localOps 4 1 0+callWith 5+n.cost⟩

def packet (u : Locker q I K) (j : Pk) : Result (Locker q I K) :=
  let a := u.admit j.a j.x
  let b := a.value.admit j.b j.y
  ⟨b.value,2*callWith 3+a.cost+b.cost+localOps 6 0 0⟩

def bump (u : Locker q I K) : Result (Locker q I K) :=
  ⟨{u with child := u.child+1},localOps 5 0 5+arith1⟩

theorem Stores.proxy {c : Machine I X} {q : Room c.slot} {u : Locker q I K}
    (h : Stores u M) (a : X) :
    (u.proxy a).value = c.proxy M a := by
  rw [Locker.proxy,u.names.proxy_ok M.book h.key,Machine.proxy,←h.listed]
  rfl

theorem Stores.combine (h : Stores u₀ M) (a b : X) :
    Stores (u₀.combine a b).value (tie M a b) := by
  have k := u₀.names.combine_ok a b
  refine ⟨k.1.trans ?_,k.2.1.trans h.listed,h.used,h.val,h.spare,h.child⟩
  change fuse u₀.key _ _ = _
  rw [h.key];rfl

theorem Stores.place (h : Stores u₀ M) (a : X) (ls : List X) (x : I → K) (z : Bool) :
    Stores (u₀.place a ls x z).value (M.write a ls x z) := by
  have k := u₀.names.insert_ok a z
  refine ⟨k.1.trans ?_,k.2.1.trans ?_,?_,?_,rfl,h.child⟩
  · change Function.update u₀.key _ _ = _
    rw [h.key];rfl
  · change (if z then insert a u₀.listed else u₀.listed) = _
    rw [h.listed];rfl
  · exact congrArg (insert a) h.used
  exact congrArg (fun f => Function.update f a x) h.val

theorem Stores.admit (h : Stores u₀ M) (a : X) (x : I → K) :
    Stores (u₀.admit a x).value (M.admit a x) := by
  rw [Locker.admit,h.used,Tape.admit]
  split
  · exact h
  rw [h.spare]
  exact h.place a _ x false

theorem Stores.packet (h : Stores u₀ M) (j : Pk) :
    Stores (u₀.packet j).value (j.start M) :=
  (h.admit j.a j.x).admit j.b j.y

theorem Stores.bump (h : Stores u₀ M) :
    Stores u₀.bump.value {M with child := M.child+1} :=
  ⟨h.key,h.listed,h.used,h.val,h.spare,congrArg Nat.succ h.child⟩

end Locker

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

