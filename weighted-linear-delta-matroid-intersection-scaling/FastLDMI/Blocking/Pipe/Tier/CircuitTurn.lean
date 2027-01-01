import FastLDMI.Blocking.Pipe.Tier.CircuitReplay

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V W : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ χ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v l r : ℕ}

variable {p p' p'' : Pad I} {R R' R'' : Frame I}

variable {q : Room d} {s : Table q I K} {b₀ b₁ : Memo X I K}
    {Y G : Type} {P : Pad I → Y → Prop} {Q : Pad I → G → Prop}
    {z : Result (Table q I K × Y)}

variable [Fintype X]

variable {xx yy : List (Ack I K)} {rs rt : List (Reply I K)}
    {ord : I → X} {rx : Ack I K} {ry : Reply I K}
    {π : Option (Plan I K)} {τ : Option (LayoutPlan I K)}
    {f : ForkData I X K} {w : Option (X × (I → K))}

variable {ij : ℕ × ℕ} {uv : Sides I}


def Turn.run (A : I → I → K) (L : Finset I) (ord : I → X) :
    Turn I X K → AnswerOp q I K
  | .skip j,s => parseNode (chain (receive j s) fun _ s => answer j.b none s)
  | .play j d,s => parseNode (chain (receive j s) fun _ s => d.run A L ord (0,0) s)

theorem repainted (y : PacketLog I X K) (A : I → I → K) (T L : Finset I)
    (ord : I → X) (b₀ : Memo X I K) (ψ : I → I) :
    (y.eval A T L ord (b₀,ψ)).1.2 = ψ ∨
      ∃ U, (y.eval A T L ord (b₀,ψ)).2 = .loss U ∧
        (y.eval A T L ord (b₀,ψ)).1.2 = over T ψ U := by
  cases y with
  | skip => exact .inl rfl
  | play j d =>
    simp only [PacketLog.eval,PacketLog.repaint]
    cases (d.eval A T L ord ψ (PacketLog.putPacket b₀ j) (∅,∅)).2 with
    | loss => exact .inr ⟨_,rfl,rfl⟩
    | win => exact .inl rfl

theorem Turns.run {x : Turn I X K} {y : PacketLog I X K} (t : Turns R p x y)
    (A : I → I → K) (L : Finset I) (ord : I → X) (g : R.Refines R') (v : R'.Admits ψ)
    (f₀ : Inside R'.vertices y.strokes) (h : Stores R' s b₀) (e : p.Ext s.pad) :
    Run R' s (y.eval A R'.vertices L ord (b₀,ψ)).1.1
      (isAck (y.eval A R'.vertices L ord (b₀,ψ)).2 R') (x.run A L ord s)
      (128*y.strokes.length) := by
  cases t with
  | skip =>
    rw [Turn.run,PacketLog.eval]
    refine Run.weaken (n:=11) (Run.parseNode (n:=10) ?_) (by simp [PacketLog.strokes])
    refine (h.receive _).chain (m:=4) ?_
    intro s₁ _ _ h₁ _
    exact h₁.answer _ Maybe.none
  | @play j u y t =>
    rw [Turn.run,PacketLog.eval,PacketLog.repaint]
    rw [PacketLog.strokes] at f₀
    refine Run.weaken (n:=5+1+128*y.strokes.length+1) (Run.parseNode ?_)
      (by simp only [PacketLog.strokes,List.length_cons];omega)
    refine (h.receive j).chain ?_
    intro s₁ _ e₁ h₁ _
    exact t.run A L ord g v f₀.tail h₁ (e.trans e₁) (.zero ..)


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
