import FastLDMI.Blocking.Pipe.Tier.CircuitRead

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


abbrev Align (R : Frame I) (p : Pad I) := List.Forall₂ (Echo (K:=K) R p)

theorem cut_list (h : Align R p xx (rs ++ rt)) :
    ∃ xs ys, Align R p xs rs ∧ Align R p ys rt ∧ xx = xs ++ ys := by
  induction rs generalizing xx with
  | nil => exact ⟨[],xx,.nil,h,rfl⟩
  | cons a rs ih =>
    rw [List.cons_append] at h
    obtain ⟨u,v,y,hv,rfl⟩ := List.forall₂_cons_right_iff.mp h
    obtain ⟨xs,ys,t,s,rfl⟩ := ih hv
    exact ⟨u::xs,ys,.cons y t,s,rfl⟩

theorem Echo.won (e : Echo R p rx ry) : rx.won = wins ry := by cases e <;> rfl

inductive Paths (R : Frame I) (p : Pad I) : Hop I X K → PathLog I X K → Prop
  | leaf {e u v} : Echo R p u v → Paths R p (.leaf e u) (.leaf e v)
  | cut {e i a x y} : Paths R p x y → Paths R p (.cut e i a x) (.cut e i a y)
  | resume {e i a x y z w} : Paths R p x y → Paths R p z w →
      Paths R p (.resume e i a x z) (.resume e i a y w)

theorem paths {y : PathLog I X K} (v : y.valid) (h : Align R p xx y.answers) :
    ∃ x, Paths R p x y ∧ x.valid ∧ x.won = y.won ∧
      x.strokes = y.strokes ∧ x.answers = xx := by
  induction y generalizing xx with
  | leaf e r =>
    obtain ⟨x,t,a,b,rfl⟩ := List.forall₂_cons_right_iff.mp h
    obtain rfl := List.forall₂_nil_right_iff.mp b
    exact ⟨.leaf e x,.leaf a,trivial,a.won,rfl,rfl⟩
  | cut e i a y ih =>
    obtain ⟨x,k,w,t,u,d⟩ := ih v.1 h
    exact ⟨.cut e i a x,.cut k,⟨w,t.trans v.2⟩,rfl,congrArg (_ :: ·) u,d⟩
  | resume e i a y z ih jh =>
    obtain ⟨xs,ys,h₁,h₂,rfl⟩ := cut_list (rs:=y.answers) (rt:=z.answers) h
    obtain ⟨x,k,w,t,u,d⟩ := ih v.1 h₁
    obtain ⟨c,l,g,m,j,b⟩ := jh v.2.2 h₂
    refine ⟨.resume e i a x c,.resume k l,⟨w,t.trans v.2.1,g⟩,m,?_,?_⟩
    · rw [Hop.strokes,PathLog.strokes,u,j]
    rw [Hop.answers,d,b]


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
