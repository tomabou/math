import FastLDMI.Blocking.Pipe.Tier.HandleHop

/-! Optional route plans and update sides preserve the same table action and exact price. -/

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

theorem submit_ok (f : Translation I U K) (L : Finset I) (ord : I → X)
    (a b : X) (d : Hop I X U) (s : Table q I U) :
    f.Checks (Option.map f.layout) (d.submit L ord a b s)
      ((f.hop d).submit L ord a b (f.table s)) := by
  unfold Hop.submit
  exact (f.hop_ok L ord d s).chain (f.join_ok a b b)

theorem enclose_ok (f : Translation I U K) (L : Finset I) (a : X)
    (t : Option (LayoutPlan I U)) (s : Table q I U) :
    f.Checks (Option.map f.layout) (enclose L a t s)
      (enclose L a (t.map f.layout) (f.table s)) := by
  cases t <;> rfl

theorem relay_ok (f : Translation I U K) (L : Finset I) (ord : I → X)
    (a b i j : X) (d : Hop I X U) (s : Table q I U) :
    f.Checks (Option.map f.layout) (d.relay L ord a b i j s)
      ((f.hop d).relay L ord a b i j (f.table s)) := by
  unfold Hop.relay
  exact (f.submit_ok L ord i j d s).chain fun u t =>
    (f.enclose_ok L a u t).chain (f.enclose_ok L b)

theorem loaded_ok (f : Translation I U K) (b e : X) (x : I → U) (z : Bool) (s : Table q I U) :
    f.Checks id (Wire.loaded b e x z s) (Wire.loaded b e (f.row x) z (f.table s)) := by
  unfold Wire.loaded
  refine (f.inserted e x s).chain ?_
  intro _ t
  cases z <;> rfl

def plain (f : Translation I U K) : Plain I X U → Plain I X K
  | .stop a b => .stop a b
  | .lift a b e x z d => .lift a b e (f.row x) z (f.hop d)

theorem plain_ok (f : Translation I U K) (L : Finset I) (ord : I → X) (p : Plain I X U)
    (s : Table q I U) :
    f.Checks (Option.map f.layout) (p.run L ord s) ((f.plain p).run L ord (f.table s)) := by
  cases p with
  | stop => rfl
  | lift a b e x z d =>
    simp only [plain,Plain.run]
    exact ((f.loaded_ok b e x z s).chain fun _ t =>
      (f.submit_ok L ord a e d t).chain (f.join_ok a b e)).parseNode


end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

