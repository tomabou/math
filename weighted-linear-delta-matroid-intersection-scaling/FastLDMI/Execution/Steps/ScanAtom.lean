import FastLDMI.Execution.Steps.Events

/-! The primitive instructions. The evaluator returns a value and the
events performed to produce it, including the test guarding division. -/

namespace FastLDMI.Steps

variable {V K A B : Type} [DecidableEq V] [Field K] [DecidableEq K] {f : A → B}

def scanAtom (p : Scan.Machine.Atom V K f) : A → Evaluation B :=
  match p with
  | .copy => fun x => ⟨x,[.load]⟩
  | .left => fun x => ⟨x.1,[.load]⟩
  | .right => fun x => ⟨x.2,[.load]⟩
  | .read => fun x => ⟨x.1 x.2,[.fetch]⟩
  | .indexEq => fun x => ⟨decide (x.1 = x.2),[.compare]⟩
  | .slot k => fun _ => ⟨k,[.literal]⟩
  | .kind k => fun _ => ⟨k,[.literal]⟩
  | .isKind k => fun x => ⟨decide (x = k),[.compare]⟩
  | .no => fun _ => ⟨none,[.literal]⟩
  | .yes => fun x => ⟨some x,[.store]⟩
  | .not => fun x => ⟨!x,[.arithmetic]⟩
  | .both => fun x => ⟨x.1 && x.2,[.arithmetic]⟩
  | .either => fun x => ⟨x.1 || x.2,[.arithmetic]⟩
  | .zero => fun _ => ⟨0,[.literal]⟩
  | .one => fun _ => ⟨1,[.literal]⟩
  | .isZero => fun x => ⟨decide (x = 0),[.zero]⟩
  | .minus => fun x => ⟨x.1 - x.2,[.field]⟩
  | .times => fun x => ⟨x.1 * x.2,[.field]⟩
  | .quotient => fun x => if x.2 = 0 then ⟨0,[.zero,.branch,.literal]⟩
      else ⟨x.1 / x.2,[.zero,.branch,.divide]⟩
  | .init => fun _ => ⟨0,[.literal]⟩
  | .inc => fun x => ⟨x + 1,[.index]⟩
  | .less => fun x => ⟨decide (x.1 < x.2),[.compare]⟩
  | .tags => fun x => ⟨x.tag,[.load]⟩
  | .kinds => fun x => ⟨x.kind,[.load]⟩
  | .hub => fun x => ⟨x.hub,[.load]⟩
  | .table => fun x => ⟨x.B,[.load]⟩
  | .row => fun x => ⟨x.c,[.load]⟩
  | .stamps => fun x => ⟨x.stamp,[.load]⟩
  | .sides => fun x => ⟨x.side,[.load]⟩
  | .coefficients => fun x => ⟨x.coeff,[.load]⟩
  | .flags => fun x => ⟨x.seen,[.load]⟩
  | .parents => fun x => ⟨x.first,[.load]⟩
  | .clock => fun x => ⟨x.last,[.load]⟩

theorem scanAtom_exact (p : Scan.Machine.Atom V K f) (x : A) :
    (scanAtom p x).Emits (f x) p.time := by
  cases p <;> first | exact ⟨rfl,rfl⟩ | (unfold scanAtom; dsimp only; split <;> simp_all [Evaluation.Emits,Scan.Machine.Atom.time])

end FastLDMI.Steps
