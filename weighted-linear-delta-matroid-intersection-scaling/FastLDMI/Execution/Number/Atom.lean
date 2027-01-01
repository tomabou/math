import FastLDMI.Numeric.Code.Build
import FastLDMI.Execution.Steps.Bitmap

/-! Numerical scalar instructions. An equality witness restricts the operands to an index, a natural number, a bit, or a rule tag. -/

namespace FastLDMI.Steps
open Numeric Numeric.Machine Evaluation
variable {A : Type}

def numberEq [DecidableEq A] (s : Scalar A) : A × A → Evaluation Bool :=
  match s with
  | .index => fun x => ⟨decide (x.1 = x.2),[.compare]⟩
  | .nat => fun x => ⟨decide (x.1 = x.2),[.compare]⟩
  | .bool => fun x => ⟨decide (x.1 = x.2),[.compare]⟩
  | .rule => fun x => ⟨decide (x.1 = x.2),[.compare]⟩

theorem numberEq_exact [DecidableEq A] (s : Scalar A) (x : A × A) :
    (numberEq s x).Emits (decide (x.1 = x.2)) 1 := by
  cases s <;> exact ⟨rfl,rfl⟩

variable {B : Type} {f : A → B}

def numberAtom (p : Atom f) : A → Evaluation B :=
  match p with
  | .copy => fun x => ⟨x,[.load]⟩
  | .left => fun x => ⟨x.1,[.load]⟩
  | .right => fun x => ⟨x.2,[.load]⟩
  | .read => fun x => ⟨x.1 x.2,[.fetch]⟩
  | .test => fun x => ⟨decide (x.2 ∈ x.1),[.fetch]⟩
  | @Atom.eq _ _ s => numberEq s
  | .low n _ => fun _ => ⟨n,[.literal]⟩
  | .flag b => fun _ => ⟨b,[.literal]⟩
  | .tag r => fun _ => ⟨r,[.literal]⟩
  | .plus => fun x => ⟨x.1 + x.2,[.arithmetic]⟩
  | .minus => fun x => ⟨x.1 - x.2,[.arithmetic]⟩
  | .times => fun x => ⟨x.1 * x.2,[.arithmetic]⟩
  | .le => fun x => ⟨decide (x.1 ≤ x.2),[.compare]⟩
  | .lt => fun x => ⟨decide (x.1 < x.2),[.compare]⟩
  | .integer => fun x => ⟨(x : ℤ),[.arithmetic]⟩
  | .and => fun x => ⟨x.1 && x.2,[.arithmetic]⟩
  | .or => fun x => ⟨x.1 || x.2,[.arithmetic]⟩
  | .xor => fun x => ⟨Bool.xor x.1 x.2,[.arithmetic]⟩
  | .not => fun x => ⟨!x,[.arithmetic]⟩
  | .none => fun _ => ⟨none,[.literal]⟩
  | .some => fun x => ⟨some x,[.store]⟩
  | .verts => fun x => ⟨x.verts,[.load]⟩
  | .edges => fun x => ⟨x.edges,[.load]⟩
  | .src => fun x => ⟨x.src,[.load]⟩
  | .dst => fun x => ⟨x.dst,[.load]⟩
  | .shade => fun x => ⟨x.shade,[.load]⟩
  | .side => fun x => ⟨x.side,[.load]⟩
  | .pos => fun x => ⟨x.pos,[.load]⟩
  | .len => fun x => ⟨x.len,[.load]⟩

theorem numberAtom_exact (p : Atom f) (x : A) :
    (numberAtom p x).Emits (f x) 1 := by
  cases p with
  | eq s => exact numberEq_exact s x
  | _ => exact ⟨rfl,rfl⟩

end FastLDMI.Steps
