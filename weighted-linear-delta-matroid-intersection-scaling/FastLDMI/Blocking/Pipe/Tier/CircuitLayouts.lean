import FastLDMI.Blocking.Pipe.Tier.CircuitPointer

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

inductive Layout (R : Frame I) (p : Pad I) : LayoutPlan I K → Plan I K → Prop
  | base (i j : I) : Layout R p (.base i j) (.base i j)
  | add {i q v} : Layout R p q v → Layout R p (.add i q) (.add i v)
  | put {n U H x q v} : Mask R p n U → Layout R p q v →
      Layout R p (.put n H x q) (.put U H x v)

namespace Layout
variable {q : LayoutPlan I K} {π : Plan I K}

theorem grow (a : Layout R p q π) (g : p.Ext p') : Layout R p' q π := by
  induction a with
  | base i j => exact .base i j
  | add _ ih => exact .add ih
  | put k _ ih => exact .put (k.grow g) ih

theorem later (a : Layout R p q π) (s : R.Refines R') : Layout R' p q π := by
  induction a with
  | base i j => exact .base i j
  | add _ ih => exact .add ih
  | put k _ ih => exact .put (k.later s) ih

theorem valid (a : Layout R p q π) : q.valid p.board.length := by
  rw [p.counted]
  induction a with
  | base => trivial
  | add _ ih => exact ih
  | put k _ ih => exact ⟨k.valid,ih⟩

theorem length (a : Layout R p q π) : q.words = RestorePlan.words π := by
  induction a <;> simp_all only [LayoutPlan.words,RestorePlan.words] <;> omega

end Layout

inductive Ack (I K : Type)
  | loss (mask : ℕ)
  | win (plan : LayoutPlan I K)

inductive Echo (R : Frame I) (p : Pad I) : Ack I K → Reply I K → Prop
  | loss {n U} : Mask R p n U → Echo R p (.loss n) (.loss U)
  | win {q v} : Layout R p q v → Echo R p (.win q) (.win v)

inductive Maybe (R : Frame I) (p : Pad I) :
    Option (LayoutPlan I K) → Option (Plan I K) → Prop
  | none : Maybe R p none none
  | some {q v} : Layout R p q v → Maybe R p (some q) (some v)

theorem Echo.grow {a : Ack I K} {c : Reply I K} (h : Echo R p a c) (g : p.Ext p') :
    Echo R p' a c := by
  cases h with
  | loss a => exact .loss (a.grow g)
  | win a => exact .win (a.grow g)

theorem Echo.later {a : Ack I K} {c : Reply I K} (h : Echo R p a c) (s : R.Refines R') :
    Echo R' p a c := by
  cases h with
  | loss a => exact .loss (a.later s)
  | win a => exact .win (a.later s)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
