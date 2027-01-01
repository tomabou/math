import FastLDMI.Audit.Field.Widths

/-!
Check the *syntax* of a compiled multiplication procedure. A pack
length and a radix must be fixed constants R. A scalar length literal
or a clipping bound must name one of the available headers D. An
ordinary loop has an explicit bound subprogram, checked recursively.
-/
namespace FastLDMI.Audit.FieldCheck
open MM

variable {F A B : Type} [Zero F] [One F] [Add F] [Sub F] [Mul F]

def legal (D R : Nat → Prop) {A B : Type} {f : A → B} (p : Code F f) : Prop :=
  match p with
  | .extent i => D i
  | @Code.joinIdx _ _ _ _ _ _ a _ => R a
  | @Code.highIdx _ _ _ _ _ _ a _ => R a
  | @Code.lowIdx _ _ _ _ _ _ a _ => R a
  | @Code.clip _ _ _ _ _ _ _ m _ => D m
  | .seq u v => legal D R u ∧ legal D R v
  | .pair u v => legal D R u ∧ legal D R v
  | .tab d u => legal D R d ∧ legal D R u
  | .sum d u => legal D R d ∧ legal D R u
  | @Code.pack _ _ _ _ _ _ _ _ n _ p => R n ∧ ∀ i, legal D R (p i)
  | _ => True

abbrev supplied (D R : Nat → Prop) (p : Program F A B) := legal D R p.code

end FastLDMI.Audit.FieldCheck
