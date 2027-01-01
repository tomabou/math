import FastLDMI.Blocking.Pipe.Scalar.Frames

/-! Pattern views of the finite state variants. A view performs one tag read and branch, then field loads, pair and sum stores. There are at most seven fields and eleven tags. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

def faceView : Face I X K →
    (Packet I X K) ⊕ (Lane I K × X)
  | .root t0 => (.inl (t0))
  | .inner t0 t1 => (.inr (t0,t1))

def trailView : TrailB I X K →
    Unit ⊕ (Face I X K × I × Option (X × X) × TrailB I X K) ⊕ (Face I X K × I × Option (X × X) × Finset I × TrailB I X K)
  | .stop  => (.inl ())
  | .first t0 t1 t2 t3 => (.inr (.inl (t0,t1,t2,t3)))
  | .second t0 t1 t2 t3 t4 => (.inr (.inr (t0,t1,t2,t3,t4)))

def hookView : Hook I X K →
    Unit ⊕ (X × X × Hook I X K) ⊕ (X × Option X × (I → K) × Hook I X K)
  | .stop  => (.inl ())
  | .tie t0 t1 t2 => (.inr (.inl (t0,t1,t2)))
  | .resume t0 t1 t2 t3 => (.inr (.inr (t0,t1,t2,t3)))

def ctxtView : ContextA I K →
    Unit ⊕ ((I → K) × (I → K) × I) ⊕ (Lane I K × I × ContextA I K) ⊕ (Lane I K × ContextA I K)
  | .stop  => (.inl ())
  | .root t0 t1 t2 => (.inr (.inl (t0,t1,t2)))
  | .left t0 t1 t2 => (.inr (.inr (.inl (t0,t1,t2))))
  | .right t0 t1 => (.inr (.inr (.inr (t0,t1))))

def foreView : Front I X K →
    ((I → I) × (X → X)) ⊕ ((I → I) × (X → X) × Packet I X K) ⊕ ((I → I) × (X → X) × (I → K) × (I → K)) ⊕ ((I → I) × (X → X) × Lane I K × ContextA I K) ⊕ ((I → I) × (X → X) × Finset I × ContextA I K)
  | .idle t0 t1 => (.inl (t0,t1))
  | .notify t0 t1 t2 => (.inr (.inl (t0,t1,t2)))
  | .root t0 t1 t2 t3 => (.inr (.inr (.inl (t0,t1,t2,t3))))
  | .look t0 t1 t2 t3 => (.inr (.inr (.inr (.inl (t0,t1,t2,t3)))))
  | .back t0 t1 t2 t3 => (.inr (.inr (.inr (.inr (t0,t1,t2,t3)))))

def chitView : Chit I X K →
    (Packet I X K × Bool) ⊕ Unit ⊕ (I)
  | .item t0 t1 => (.inl (t0,t1))
  | .leaf  => (.inr (.inl ()))
  | .fork t0 => (.inr (.inr (t0)))

def curView : Cursor I X K →
    ((I → I) × ActiveTape X I K) ⊕ (TaskB I X K × ActiveTape X I K) ⊕ (TaskB I X K × ActiveTape X I K) ⊕ (TaskB I X K × ActiveTape X I K × I) ⊕ (TaskB I X K × ActiveTape X I K) ⊕ (TaskB I X K × ActiveTape X I K × X × X) ⊕ (TaskB I X K × ActiveTape X I K × Bool × X × Option X × (I → K) × Hook I X K) ⊕ (TaskB I X K × ActiveTape X I K × Bool × X × Hook I X K) ⊕ (TaskB I X K × ActiveTape X I K × ℕ × Finset I) ⊕ (TaskB I X K × ActiveTape X I K × Finset I) ⊕ ((I → I) × ActiveTape X I K × TrailB I X K × Finset I)
  | .idle t0 t1 => (.inl (t0,t1))
  | .start t0 t1 => (.inr (.inl (t0,t1)))
  | .read t0 t1 => (.inr (.inr (.inl (t0,t1))))
  | .branch t0 t1 t2 => (.inr (.inr (.inr (.inl (t0,t1,t2)))))
  | .bottom t0 t1 => (.inr (.inr (.inr (.inr (.inl (t0,t1))))))
  | .flat t0 t1 t2 t3 => (.inr (.inr (.inr (.inr (.inr (.inl (t0,t1,t2,t3)))))))
  | .walk t0 t1 t2 t3 t4 t5 t6 => (.inr (.inr (.inr (.inr (.inr (.inr (.inl (t0,t1,t2,t3,t4,t5,t6))))))))
  | .pop t0 t1 t2 t3 t4 => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (t0,t1,t2,t3,t4)))))))))
  | .swallow t0 t1 t2 t3 => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (t0,t1,t2,t3))))))))))
  | .confirm t0 t1 t2 => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (t0,t1,t2)))))))))))
  | .back t0 t1 t2 t3 => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (t0,t1,t2,t3)))))))))))

inductive MatchOp (w : Zone I X K) : {D E : Type} → (D → E) → Type 1 where
  | face : MatchOp w (@faceView I X K)
  | trail : MatchOp w (@trailView I X K)
  | hook : MatchOp w (@hookView I X K)
  | ctxt : MatchOp w (@ctxtView I K)
  | fore : MatchOp w (@foreView I X K)
  | chit : MatchOp w (@chitView I X K)
  | cur : MatchOp w (@curView I X K)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
