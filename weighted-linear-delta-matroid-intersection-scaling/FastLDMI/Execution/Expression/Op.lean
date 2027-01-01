import FastLDMI.Numeric.Entry.Code.Expr
import FastLDMI.Execution.Steps.Events

/-! Scalar operations, including the projections of the shared tree and canopy handles. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type} [Field K] {m n k : ℕ} {f : A → B}

def entryOp (p : Op K f) : A → Evaluation B :=
  match p with
  | .iden => fun x => ⟨x,[.load]⟩
  | .left => fun x => ⟨x.1,[.load]⟩
  | .right => fun x => ⟨x.2,[.load]⟩
  | .read => fun x => ⟨x.1 x.2,[.fetch]⟩
  | .member => fun x => ⟨decide (x.2 ∈ x.1),[.fetch]⟩
  | .bit b => fun _ => ⟨b,[.literal]⟩
  | .first h => fun _ => ⟨⟨0,h⟩,[.literal]⟩
  | .natZero => fun _ => ⟨0,[.literal]⟩
  | .coord e => fun x => ⟨Fin.cast e x,[.load]⟩
  | .l => fun x => ⟨.inl x,[.tag]⟩
  | .r => fun x => ⟨.inr x,[.tag]⟩
  | .zero => fun _ => ⟨0,[.literal]⟩
  | .one => fun _ => ⟨1,[.literal]⟩
  | .add => fun x => ⟨x.1 + x.2,[.field]⟩
  | .mul => fun x => ⟨x.1 * x.2,[.field]⟩
  | .div => fun x => ⟨x.1 / x.2,[.divide]⟩
  | @Op.isZero _ _ e => fun x => ⟨@decide (x = 0) (e x 0),[.zero]⟩
  | .sub => fun x => ⟨x.1 - x.2,[.field]⟩
  | .neg => fun x => ⟨-x,[.field]⟩
  | .fromNat => fun x => ⟨(x : ℤ),[.arithmetic]⟩
  | .constant v _ => fun _ => ⟨(v : ℤ),[.literal]⟩
  | .plus => fun x => ⟨x.1 + x.2,[.arithmetic]⟩
  | .minus => fun x => ⟨x.1 - x.2,[.arithmetic]⟩
  | .times => fun x => ⟨x.1 * x.2,[.arithmetic]⟩
  | .negate => fun x => ⟨-x,[.arithmetic]⟩
  | .halve => fun x => ⟨x / 2,[.arithmetic]⟩
  | .tree => fun p => ⟨p.tree,[.load]⟩
  | .site => fun p => ⟨p.site,[.load]⟩
  | .contact => fun p => ⟨p.contact,[.load]⟩
  | .coeff => fun p => ⟨p.coeff,[.load]⟩
  | .price => fun p => ⟨p.q,[.load]⟩
  | .verts => fun p => ⟨p.verts,[.load]⟩
  | .edges => fun p => ⟨p.edges,[.load]⟩
  | .src => fun p => ⟨p.src,[.load]⟩
  | .dst => fun p => ⟨p.dst,[.load]⟩
  | .shade => fun p => ⟨p.shade,[.load]⟩
  | .side => fun p => ⟨p.side,[.load]⟩
  | .pos => fun p => ⟨p.pos,[.load]⟩
  | .len => fun p => ⟨p.len,[.load]⟩

theorem entryOp_exact (p : Op K f) (x : A) : (entryOp p x).Emits (f x) 1 := by
  cases p <;> exact ⟨rfl,rfl⟩

end FastLDMI.Steps
