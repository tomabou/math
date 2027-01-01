import FastLDMI.Blocking.Pipe.Tier.HandleAdmit

/-! Path instructions pass opaque row handles without inspecting their contents. -/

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

namespace Translation

variable {f : Translation I U K} {s : Table q I U}

variable [Fintype X] {ord : I → X} {ij : ℕ × ℕ}
   {u : Ack I U} {v : Option (LayoutPlan I U)} {w : Option (X × (I → U))}
   {p : Packet I X U} {k : ForkData I X U}

def hop (f : Translation I U K) : Hop I X U → Hop I X K
  | .leaf e r => .leaf e (f.ack r)
  | .cut e i a d => .cut e i a (hop f d)
  | .resume e i a d n => .resume e i a (hop f d) (hop f n)

theorem leaf_ok (f : Translation I U K) (e : X) (r : Ack I U) (s : Table q I U) :
    f.Checks (Option.map f.layout) (leaf e r s) (leaf e (f.ack r) (f.table s)) := by
  cases r <;> rfl

theorem rise_ok (f : Translation I U K) (L : Finset I) (ord : I → X) (i : I)
    (t : Option (LayoutPlan I U)) (s : Table q I U) :
    f.Checks (Option.map f.layout) (rise L ord i t s) (rise L ord i (t.map f.layout) (f.table s)) := by
  cases t <;> rfl

theorem join_ok (f : Translation I U K) (a b e : X) (t : Option (LayoutPlan I U))
    (s : Table q I U) :
    f.Checks (Option.map f.layout) (join a b e t s) (join a b e (t.map f.layout) (f.table s)) := by
  cases t <;> rfl

theorem hop_ok (f : Translation I U K) (L : Finset I) (ord : I → X)
    (d : Hop I X U) (s : Table q I U) :
    f.Checks (Option.map f.layout) (d.run L ord s) ((f.hop d).run L ord (f.table s)) := by
  induction d generalizing s with
  | leaf e r => exact (f.leaf_ok e r s).parseNode
  | cut e i a d ih =>
    simp only [hop,Hop.run]
    exact ((ih s).chain (f.rise_ok L ord i)).parseNode
  | resume e i a d n ih jh =>
    simp only [hop,Hop.run]
    exact ((ih s).chain fun _ t => (f.attached a e e t).chain fun _ y => jh y).parseNode


end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

