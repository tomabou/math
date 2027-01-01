import FastLDMI.Blocking.Pipe.Tier.LiteLocalFront

/-! Row handles during circuit reconstruction. A row interpretation is completely arbitrary, with no algebraic hypothesis on its payload type. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K U D : Type} [LinearOrder I] [LinearOrder X]
    {d : Arms.Dag.Order X} {q : Room d} {L H T : Finset I}
    {i j : I} {a b c : X} {n m : ℕ}
    {R S Y Z : Type} {x : I → U} {A : I → I → U}

structure Translation (I U K : Type) where
  row : (I → U) → I → K

namespace Translation

variable (f : Translation I U K)

def matrix (A : I → I → U) (i : I) := f.row (A i)

def packet (j : Packet I X U) : Packet I X K := ⟨j.a,j.b,f.row j.x,f.row j.y⟩
def loan (z : X × (I → U)) := (z.1,f.row z.2)
def loaded (z : X × (I → U) × Bool) := (z.1,f.row z.2.1,z.2.2)
def fork (x : ForkData I X U) : ForkData I X K := ⟨x.k,x.kind,x.loan,f.row x.value⟩

def stroke : Stroke I X U → Stroke I X K
  | .issue j t => .issue (f.packet j) t
  | .beginAt x y o => .beginAt x y o
  | .empty => .empty
  | .wipe w => .wipe (w.map f.loan)
  | .flat x y z => .flat x y (z.map f.loaded)
  | .split a => .split (f.fork a)
  | .descend e t => .descend e t

def plan : Plan I U → Plan I K
  | .base i j => .base i j
  | .add i u => .add i (plan u)
  | .put V H x u => .put V H (f.row x) (plan u)

def reply : Reply I U → Reply I K
  | .loss s => .loss s
  | .win p => .win (f.plan p)

def layout : LayoutPlan I U → LayoutPlan I K
  | .base i j => .base i j
  | .add i u => .add i (layout u)
  | .put n H x u => .put n H (f.row x) (layout u)

def ack : Ack I U → Ack I K
  | .loss n => .loss n
  | .win p => .win (f.layout p)

def bid (x : Bid D I U) : Bid D I K := ⟨x.token,f.row x.x,f.row x.y⟩
def slip (x : Slip I X U) : Slip I X K := (x.1,x.2.map f.stroke)
def compact (x : Compact I X U) : Compact I X K := ⟨x.flags,x.layers.map f.slip,x.bottom.map f.reply⟩
def finalPair (x : Bid D I U × LayoutPlan I U) := (f.bid x.1,f.layout x.2)
def chart (x : Lite.Chart D I U) : Lite.Chart D I K :=
  ⟨x.board,x.roots,x.selection.map f.finalPair⟩

end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

