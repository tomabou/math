import FastLDMI.Audit.Field.Table

/-!
An inner stage has private lengths x+1 and y+1. Instead of assuming
these additions as precomputed input, absorb them into one bounded
offset literal at compile time. This is an alternative implementation
of precisely the nine original sizing events.
-/
namespace FastLDMI.Audit.FieldCheck
open LDMI

def expand (D : Dimensions) : Bool → Dimensions
  | false => D
  | true => ⟨D.n,D.x+1,D.y+1⟩

structure Header where
  pub : Fin 313
  left : Fin 313
  right : Fin 313
  offset : Fin 937

def header (b : Bool) (e : Coefficients) : Header :=
  ⟨e.publicSize,e.leftSize,e.rightSize,if b
    then ⟨e.extra.val+e.leftSize.val+e.rightSize.val, by omega⟩
    else ⟨e.extra.val,by omega⟩⟩

def Header.evaluate (u : Header) (p : Dimensions) : Execution ℕ :=
  let v := u.pub.val*p.n + u.left.val*p.x + u.right.val*p.y + u.offset.val
  ⟨v,[.read,.scaleIndex,.read,.scaleIndex,.addIndex,.read,.scaleIndex,.addIndex,.addIndex],2⟩

variable {I : Type} {d : Axis I} {D : Dimensions}

def realized (D : Dimensions) (k : LoopBound d) :=
  ∃ b, k.params = expand D b ∧ (header b k.size.expr).evaluate D = k.evaluate

theorem unshift (k : LoopBound d) (b : Bool) (h : k.params = expand D b) :
    realized D k := by
  refine ⟨b,h,?_⟩
  change Execution.mk _ _ _ = Execution.mk (k.size.expr.eval k.params) _ _
  congr 1
  rw [congrArg k.size.expr.eval h]
  cases b with
  | false => rfl
  | true =>
    simp only [Coefficients.eval,header,expand,if_true,Nat.mul_add,Nat.mul_one]
    omega

end FastLDMI.Audit.FieldCheck
