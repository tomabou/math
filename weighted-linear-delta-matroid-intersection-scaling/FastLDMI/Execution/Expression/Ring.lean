import FastLDMI.Execution.Expression.Correct

/-! A syntactic check for expressions using only ring arithmetic on the field. This excludes both field division and field equality. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type} [Field K] {m n k : ℕ} {f : A → B}

def ringOp (p : Op K f) : Bool :=
  match p with
  | .div | @Op.isZero _ _ _ => false
  | _ => true

def ringExpr {A B : Type} {f : A → B} (p : Expr K f) : Bool :=
  match p with
  | .atom a => ringOp a
  | .pair a b => ringExpr a && ringExpr b
  | .seq a b => ringExpr a && ringExpr b
  | .save a b => ringExpr a && ringExpr b
  | .same _ _ a b => ringExpr a && ringExpr b
  | .unpack => true
  | .branch a b c => ringExpr a && ringExpr b && ringExpr c
  | .either a b c => ringExpr a && ringExpr b && ringExpr c
  | .table _ a => ringExpr a
  | .sum a => ringExpr a
  | .mask a => ringExpr a
  | .tree a b c d e f g h =>
    ringExpr a && ringExpr b && ringExpr c && ringExpr d &&
      ringExpr e && ringExpr f && ringExpr g && ringExpr h
  | .initial a b c d => ringExpr a && ringExpr b && ringExpr c && ringExpr d
  | .correct a _ => ringExpr a

def ringEvent : Event → Bool
  | .divide | .zero => false
  | _ => true

def RingTrace (z : Evaluation A) : Prop := z.events.all ringEvent = true

theorem RingTrace.excludes {z : Evaluation A} (h : RingTrace z) :
    Event.divide ∉ z.events ∧ Event.zero ∉ z.events := by
  have q := List.all_eq_true.mp h
  exact ⟨fun m => Bool.noConfusion (q .divide m),fun m => Bool.noConfusion (q .zero m)⟩

theorem entryOp_ring (p : Op K f) (h : ringOp p = true) (x : A) :
    RingTrace (entryOp p x) := by
  cases p <;> first | rfl | exact Bool.noConfusion (show false = true from h)

end FastLDMI.Steps
