import FastLDMI.Blocking.Pipe.Tier.CircuitDuel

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


set_option maxHeartbeats 1000000 in
theorem Duels.run {x : Fight I X K} {y : DuelLog I X K} (t : Duels R p x y)
    (A : I → I → K) (L : Finset I) (ord : I → X) (g : R.Refines R') (v : R'.Admits ψ)
    (f₀ : Inside R'.vertices y.strokes) (h : Stores R' s b₀) (e : p.Ext s.pad)
    (u : Pair R' s.pad ij uv) :
    Returns R' s (y.eval A R'.vertices L ord ψ b₀ uv)
      (x.run A L ord ij s) (128*y.strokes.length) := by
  induction t generalizing s b₀ ij uv with
  | @same a b =>
    rw [Fight.run,DuelLog.eval]
    exact ((h.answer b Maybe.none).seal v a b u).weaken (m:=128) (by decide)
  | @empty a b =>
    rw [Fight.run,DuelLog.eval]
    exact ((h.done (P:=isAck _ R') (Echo.loss u.right)).seal v a b u).weaken
      (m:=256) (by decide)
  | @proxy a b i j k l x y t =>
    rw [Fight.run,DuelLog.eval]
    refine Run.weaken (n:=64*y.strokes.length+25+1+4+21)
      (sealed ?_ v a b u) (by simp only [DuelLog.strokes,List.length_cons];omega)
    unfold Choice.path
    refine (t.relay L ord i j k l g h e).chain ?_
    intro s₁ _ _ h₁ y₁
    exact h₁.answer b y₁
  | @flat a b w x y t =>
    rw [Fight.run,DuelLog.eval]
    refine Run.weaken (n:=2+1+(64*y.strokes.length+1+(4+1+5))+21)
      (sealed ?_ v a b u) (by simp only [DuelLog.strokes,List.length_cons];omega)
    unfold Choice.flat
    refine (h.fresh w).chain ?_
    intro s₁ _ e₁ h₁ _
    refine (t.run L ord g h₁ (e.trans e₁)).chain ?_
    intro s₂ _ e₂ h₂ y₂
    refine (h₂.answer b y₂).chain (m:=5) ?_
    intro s₃ _ e₃ h₃ y₃
    exact h₃.ifErase w.isSome (u.right.grow (e₁.trans (e₂.trans e₃))) y₃
  | @early a b f x y _ ih =>
    rw [Fight.run,DuelLog.eval]
    rw [DuelLog.strokes] at f₀
    refine Run.weaken (n:=2+1+(1+1+(128*y.strokes.length+1+2))+21)
      (sealed ?_ v a b u) (by simp only [DuelLog.strokes,List.length_cons];omega)
    refine (h.load f).chain ?_
    intro s₁ _ e₁ h₁ _
    refine (h₁.emit v f₀.tail.split).chain ?_
    intro s₂ _ e₂ h₂ y₂
    have g₂ := e₁.trans e₂
    refine (ih f₀.tail.tail h₂ (e.trans g₂) ((u.grow g₂).leftPair f y₂)).chain ?_
    intro s₃ _ e₃ h₃ y₃
    exact h₃.lift A L f (Mask.grow y₂ e₃) y₃
  | @again a b f x y z w _ _ ih jh =>
    rw [Fight.run,DuelLog.eval]
    rw [DuelLog.strokes] at f₀
    refine Run.weaken
      (n:=2+1+(1+1+(128*y.strokes.length+1+(128*w.strokes.length+1+24)))+21)
      (sealed ?_ v a b u) (by simp only [DuelLog.strokes,List.length_cons,List.length_append];omega)
    refine (h.load f).chain ?_
    intro s₁ _ e₁ h₁ _
    refine (h₁.emit v f₀.tail.split).chain ?_
    intro s₂ _ e₂ h₂ y₂
    have g₂ := e₁.trans e₂
    refine (ih f₀.tail.tail.left h₂ (e.trans g₂) ((u.grow g₂).leftPair f y₂)).chain ?_
    intro s₃ _ e₃ h₃ y₃
    have g₃ := g₂.trans e₃
    have j := Echo.idLoss y₃
    refine (jh f₀.tail.tail.right h₃ (e.trans g₃) ((u.grow g₃).rightPair f j)).chain ?_
    intro s₄ _ e₄ h₄ y₄
    exact h₄.unwind L f (u.grow (g₃.trans e₄)) (j.grow e₄) y₄


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
