import FastLDMI.Blocking.Pipe.Tier.HandleActions

/-! Primitive row insertion and mask-table actions operate uniformly on arbitrary row payloads. -/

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

theorem inserted (f : Translation I U K) (a : X) (x : I → U) (s : Table q I U) :
    f.Checks id (add a x s) (add a (f.row x) (f.table s)) := by
  have e : Function.update (fun j => f.row (s.val j)) a (f.row x) =
      fun j => f.row (Function.update s.val a x j) := by
    funext j
    by_cases hj : j = a
    · subst j
      simp
    simp only [Function.update_of_ne hj]
  simp only [Checks,add,output,table,e,id_eq]

theorem emitted (f : Translation I U K) (i : I) (s : Table q I U) :
    f.Checks id (emit i s) (emit i (f.table s)) := rfl

theorem combined (f : Translation I U K) (n m : ℕ) (s : Table q I U) :
    f.Checks id (combine n m s) (combine n m (f.table s)) := rfl

theorem fetched (f : Translation I U K) (a : X) (s : Table q I U) :
    f.Checks id (fetch a s) (fetch a (f.table s)) := rfl

theorem linked (f : Translation I U K) (a b : X) (n : ℕ) (s : Table q I U) :
    f.Checks id (link a b n s) (link a b n (f.table s)) := rfl

theorem attached (f : Translation I U K) (a b e : X) (s : Table q I U) :
    f.Checks id (attach a b e s) (attach a b e (f.table s)) := rfl


end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

