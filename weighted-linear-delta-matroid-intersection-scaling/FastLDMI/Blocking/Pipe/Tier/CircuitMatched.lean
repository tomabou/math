import FastLDMI.Blocking.Pipe.Tier.CircuitAlign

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


inductive Flats (R : Frame I) (p : Pad I) : Plain I X K → FlatLog I X K → Prop
  | stop {a b} : Flats R p (.stop a b) (.stop a b)
  | lift {a b e x z u v} : Paths R p u v →
      Flats R p (.lift a b e x z u) (.lift a b e x z v)

theorem flats {y : FlatLog I X K} (v : y.valid) (h : Align R p xx y.answers) :
    ∃ x, Flats R p x y ∧ x.valid ∧ x.won = y.won ∧
      x.strokes = y.strokes ∧ x.answers = xx := by
  cases y with
  | stop a b => exact ⟨.stop a b,.stop,trivial,rfl,rfl,(List.forall₂_nil_right_iff.mp h).symm⟩
  | lift a b e x z y =>
    obtain ⟨t,k,g,u,l,r⟩ := paths (y:=y) v h
    exact ⟨.lift a b e x z t,.lift k,g,u,congrArg (_ :: ·) l,r⟩

inductive Duels (R : Frame I) (p : Pad I) : Fight I X K → DuelLog I X K → Prop
  | same {a b} : Duels R p (.same a b) (.same a b)
  | proxy {a b u v i j x y} : Paths R p x y →
      Duels R p (.proxy a b u v i j x) (.proxy a b u v i j y)
  | empty {a b} : Duels R p (.empty a b) (.empty a b)
  | flat {a b w x y} : Flats R p x y → Duels R p (.flat a b w x) (.flat a b w y)
  | early {a b f x y} : Duels R p x y → Duels R p (.early a b f x) (.early a b f y)
  | again {a b f x y z w} : Duels R p x y → Duels R p z w →
      Duels R p (.again a b f x z) (.again a b f y w)

theorem duels {y : DuelLog I X K} (v : y.valid) (h : Align R p xx y.answers) :
    ∃ x, Duels R p x y ∧ x.valid ∧ x.won = y.won ∧
      x.strokes = y.strokes ∧ x.answers = xx := by
  induction y generalizing xx with
  | same a b => exact ⟨.same a b,.same,trivial,rfl,rfl,(List.forall₂_nil_right_iff.mp h).symm⟩
  | empty a b => exact ⟨.empty a b,.empty,trivial,rfl,rfl,(List.forall₂_nil_right_iff.mp h).symm⟩
  | proxy a b u z i j y =>
    obtain ⟨x,k,g,t,l,r⟩ := paths (y:=y) v h
    exact ⟨.proxy a b u z i j x,.proxy k,g,t,congrArg (_ :: ·) l,r⟩
  | flat a b w y =>
    obtain ⟨x,k,g,t,l,r⟩ := flats (y:=y) v h
    refine ⟨.flat a b w x,.flat k,g,t,?_,r⟩
    rw [Fight.strokes,DuelLog.strokes,l]
  | early a b f y ih =>
    obtain ⟨x,k,g,t,l,r⟩ := ih v.1 h
    refine ⟨.early a b f x,.early k,⟨g,t.trans v.2⟩,rfl,?_,r⟩
    rw [Fight.strokes,DuelLog.strokes,l]
  | again a b f y z ih jh =>
    obtain ⟨xs,ys,h₁,h₂,rfl⟩ := cut_list (rs:=y.answers) (rt:=z.answers) h
    obtain ⟨x,k,w,t,u,d⟩ := ih v.1 h₁
    obtain ⟨c,l,g,m,j,o⟩ := jh v.2.2 h₂
    refine ⟨.again a b f x c,.again k l,⟨w,t.trans v.2.1,g⟩,m,?_,?_⟩
    · rw [Fight.strokes,DuelLog.strokes,u,j]
    rw [Fight.answers,d,o]


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
