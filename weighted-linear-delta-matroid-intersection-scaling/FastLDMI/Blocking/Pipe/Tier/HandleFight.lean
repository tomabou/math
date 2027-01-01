import FastLDMI.Blocking.Pipe.Tier.HandleAck

/-! Induction through both children of each nested fight. No branch decision depends on the interpretation of a row handle. -/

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

def fight (f : Translation I U K) : Fight I X U → Fight I X K
  | .same a b => .same a b
  | .proxy a b u v i j d => .proxy a b u v i j (f.hop d)
  | .empty a b => .empty a b
  | .flat a b w z => .flat a b (w.map f.loan) (f.plain z)
  | .early a b k d => .early a b (f.fork k) (fight f d)
  | .again a b k d c => .again a b (f.fork k) (fight f d) (fight f c)

theorem fight_ok (f : Translation I U K) (A : I → I → U) (L : Finset I) (ord : I → X)
    (d : Fight I X U) (ij : ℕ × ℕ) (s : Table q I U) :
    f.Checks f.ack (d.run A L ord ij s)
      ((f.fight d).run (f.matrix A) L ord ij (f.table s)) := by
  induction d generalizing ij s with
  | same | empty => rfl
  | proxy a b u v i j d =>
    simp only [fight,Fight.run]
    exact (((f.relay_ok L ord u v i j d s).chain (f.answer_ok b)).chain
      (f.lock_ok a b ij)).parseNode
  | flat a b w z =>
    simp only [fight,Fight.run,Option.isSome_map]
    exact (((f.freshened w s).chain fun _ t =>
      (f.plain_ok L ord z t).chain fun p u =>
        (f.answer_ok b p u).chain (f.ifErase_ok w.isSome ij.2)).chain
      (f.lock_ok a b ij)).parseNode
  | early a b k d ih =>
    simp only [fight,Fight.run]
    exact (((f.borrowed k s).chain fun _ t =>
      (f.emitted k.k t).chain fun n u =>
        (ih (leftPair k.kind ij n) u).chain (f.lift_ok A L k.k n)).chain
      (f.lock_ok a b ij)).parseNode
  | again a b k d c ih jh =>
    simp only [fight,Fight.run]
    refine Checks.parseNode (Checks.chain (α:=f.ack) ?_ (f.lock_ok a b ij))
    refine (f.borrowed k s).chain fun _ t => (f.emitted k.k t).chain fun n u =>
      (ih (leftPair k.kind ij n) u).chain ?_
    intro p t
    rw [idLoss_ok]
    exact (jh (rightPair k.kind ij p.idLoss) t).chain (f.unwind_ok L k ij p.idLoss)


end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

