import FastLDMI.Blocking.Pipe.Tier.CircuitMatched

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


inductive Turns (R : Frame I) (p : Pad I) : Turn I X K → PacketLog I X K → Prop
  | skip {j} : Turns R p (.skip j) (.skip j)
  | play {j x y} : Duels R p x y → Turns R p (.play j x) (.play j y)

theorem turns {y : PacketLog I X K} (v : y.valid) (h : Align R p xx y.answers) :
    ∃ x, Turns R p x y ∧ x.valid ∧ x.strokes = y.strokes ∧ x.answers = xx := by
  cases y with
  | skip a => exact ⟨.skip a,.skip,trivial,rfl,(List.forall₂_nil_right_iff.mp h).symm⟩
  | play j y =>
    obtain ⟨x,k,g,_,l,r⟩ := duels (y:=y) v h
    exact ⟨.play j x,.play k,g,congrArg (_ :: ·) l,r⟩

theorem stream {ps : List (PacketLog I X K)} {st : List (Stroke I X K)}
    (v : Reading st rs ps) (h : Align R p xx rs) :
    ∃ qs, Read st xx qs ∧ List.Forall₂ (Turns R p) qs ps := by
  induction ps generalizing st xx rs with
  | nil =>
    have e : [] = rs := v.answers
    have u : [] = st := v.strokes
    subst st rs
    obtain rfl := List.forall₂_nil_right_iff.mp h
    exact ⟨[],Read.nil,.nil⟩
  | cons y ys ih =>
    have e := v.answers
    have u := v.strokes
    rw [List.flatMap_cons] at e u
    subst st rs
    obtain ⟨xs,vs,h₁,h₂,rfl⟩ := cut_list h
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp v.valid
    obtain ⟨x,g,z,t,rfl⟩ := turns (y:=y) a h₁
    obtain ⟨qs,j,d⟩ := ih ⟨b,rfl,rfl⟩ h₂
    exact ⟨x::qs,t ▸ j.cons z,.cons g d⟩


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
