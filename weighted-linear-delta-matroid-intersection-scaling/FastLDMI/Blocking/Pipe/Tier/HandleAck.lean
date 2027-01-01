import FastLDMI.Blocking.Pipe.Tier.HandleRelay

/-! Row handles flow unchanged through conditional erase, pairing, and plan restoration. -/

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

theorem answer_ok (f : Translation I U K) (a : X) (t : Option (LayoutPlan I U))
    (s : Table q I U) :
    f.Checks f.ack (Wire.answer a t s)
      (Wire.answer a (t.map f.layout) (f.table s)) := by
  cases t <;> rfl

theorem lock_ok (f : Translation I U K) (a b : X) (ij : ℕ × ℕ) (r : Ack I U)
    (s : Table q I U) :
    f.Checks f.ack (Wire.lock a b ij r s)
      (Wire.lock a b ij (f.ack r) (f.table s)) := by
  cases r <;> rfl

theorem ifErase_ok (f : Translation I U K) (z : Bool) (n : ℕ) (r : Ack I U)
    (s : Table q I U) :
    f.Checks f.ack (Wire.ifErase z n r s)
      (Wire.ifErase z n (f.ack r) (f.table s)) := by
  cases z <;> cases r <;> rfl

theorem ifTie_ok (f : Translation I U K) (l : Option (X × X)) (r : Ack I U)
    (s : Table q I U) :
    f.Checks f.ack (Wire.ifTie l r s)
      (Wire.ifTie l (f.ack r) (f.table s)) := by
  cases l with
  | none => rfl
  | some p => cases p;cases r <;> rfl

theorem restore_ok (f : Translation I U K) (L : Finset I) (n : ℕ) (x : I → U) (r : Ack I U)
    (s : Table q I U) :
    f.Checks f.ack (Wire.restore L n x r s)
      (Wire.restore L n (f.row x) (f.ack r) (f.table s)) := by
  cases r <;> rfl

theorem lift_ok (f : Translation I U K) (A : I → I → U) (L : Finset I) (i : I) (n : ℕ) (r : Ack I U)
    (s : Table q I U) :
    f.Checks f.ack (Wire.lift A L i n r s)
      (Wire.lift (f.matrix A) L i n (f.ack r) (f.table s)) := by
  cases r <;> rfl

theorem unwind_ok (f : Translation I U K) (L : Finset I) (k : ForkData I X U)
    (ij : ℕ × ℕ) (n : ℕ) (r : Ack I U) (s : Table q I U) :
    f.Checks f.ack (unwind L k ij n r s) (unwind L (f.fork k) ij n (f.ack r) (f.table s)) := by
  unfold unwind
  exact (f.restore_ok L n k.value r s).chain fun p t =>
    (f.ifErase_ok _ _ p t).chain (f.ifTie_ok k.loan)

theorem idLoss_ok (f : Translation I U K) (r : Ack I U) :
    (f.ack r).idLoss = r.idLoss := by cases r <;> rfl


end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

