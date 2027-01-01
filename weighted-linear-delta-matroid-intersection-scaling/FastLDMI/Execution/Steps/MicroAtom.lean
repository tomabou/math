import FastLDMI.Execution.Steps.Events

/-! The primitive instructions. The evaluator returns a value and the
events performed to produce it, including the test guarding division. -/

namespace FastLDMI.Steps

variable {K A B : Type} [Field K] [DecidableEq K] {f : A → B}

def microAtom (p : Micro.Atom K f) : A → Evaluation B :=
  match p with
  | .copy => fun x => ⟨x,[.load]⟩
  | .left => fun x => ⟨x.1,[.load]⟩
  | .right => fun x => ⟨x.2,[.load]⟩
  | .read _ => fun x => ⟨x.1 x.2,[.fetch]⟩
  | @Micro.Atom.eq _ _ _ _ _ _ => fun x => ⟨decide (x.1 = x.2),[.compare]⟩
  | .flag k => fun _ => ⟨k,[.literal]⟩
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
  | .divide => fun x => if x.2 = 0 then ⟨0,[.zero,.branch,.literal]⟩
      else ⟨x.1 / x.2,[.zero,.branch,.divide]⟩
  | .init => fun _ => ⟨0,[.literal]⟩
  | .inc => fun x => ⟨x + 1,[.index]⟩
  | .less => fun x => ⟨decide (x.1 < x.2),[.compare]⟩
  | .tags => fun x => ⟨x.tag,[.load]⟩
  | .kinds => fun x => ⟨x.kind,[.load]⟩
  | @Micro.Atom.test _ _ _ _ _ _ => fun x => ⟨decide (x.2 ∈ x.1),[.fetch]⟩
  | .rows => fun x => ⟨x,[.load]⟩
  | .matrix => fun x => ⟨Matrix.of x,[.load]⟩
  | .inl => fun x => ⟨Sum.inl x,[.store]⟩
  | .inr => fun x => ⟨Sum.inr x,[.store]⟩
  | .neg => fun x => ⟨-x,[.field]⟩
  | .plus => fun x => ⟨x.1 + x.2,[.field]⟩
  | .add => fun x => ⟨x.1 + x.2,[.index]⟩
  | .small k _ => fun _ => ⟨k,[.literal]⟩
  | .cast => fun x => ⟨(x : ℤ),[.arithmetic]⟩
  | .sign => fun x => ⟨-x,[.arithmetic]⟩
  | .sum => fun x => ⟨x.1 + x.2,[.arithmetic]⟩
  | .diff => fun x => ⟨x.1 - x.2,[.arithmetic]⟩
  | .product => fun x => ⟨x.1 * x.2,[.arithmetic]⟩
  | .half => fun x => ⟨x / 2,[.arithmetic]⟩
  | .le => fun x => ⟨decide (x.1 ≤ x.2),[.compare]⟩
  | .lt => fun x => ⟨decide (x.1 < x.2),[.compare]⟩
  | .same => fun x => ⟨decide (x.1 = x.2),[.compare]⟩
  | .group => fun x => ⟨x.group,[.load]⟩
  | .mode => fun x => ⟨x.mode,[.load]⟩
  | .label => fun x => ⟨x.row,[.load]⟩
  | .bed => fun x => ⟨x.toBed,[.load]⟩
  | .forest => fun x => ⟨x.nodes,[.load]⟩
  | .roots => fun x => ⟨x.m,[.load]⟩
  | .prices => fun x => ⟨x.q,[.load]⟩
  | .contacts => fun x => ⟨x.B,[.load]⟩
  | .makeData => fun x => ⟨⟨x.1,x.2.1,x.2.2⟩,[.load,.load,.load,.load,.store,.store,.store,.store]⟩
  | .makePlan => fun x => ⟨⟨x.1,x.2.1,x.2.2⟩,[.load,.load,.load,.load,.store,.store,.store,.store]⟩
  | .makeBed => fun x => ⟨⟨x.1,x.2.1,x.2.2⟩,[.load,.load,.load,.load,.store,.store,.store,.store]⟩
  | .makeStore => fun x => ⟨⟨x.1,x.2⟩,[.load,.load,.load,.load,.store,.store,.store,.store]⟩
  | .unpack => fun x => ⟨Arbor.unpack x,[.load,.load,.load,.load,.store,.store,.store,.store]⟩
  | .point => fun _ => ⟨Arbor.Twig.point,[.literal]⟩
  | .leaf => fun x => ⟨Arbor.Twig.pair x.1 x.2,[.load,.load,.load,.load,.store,.store,.store,.store]⟩
  | .fork => fun x => ⟨Arbor.Twig.fork x.1 x.2.1 x.2.2.1 x.2.2.2,[.load,.load,.load,.load,.store,.store,.store,.store]⟩

theorem microAtom_exact (p : Micro.Atom K f) (x : A) :
    (microAtom p x).Emits (f x) p.time := by
  cases p <;> first | exact ⟨rfl,rfl⟩ | (unfold microAtom; dsimp only; split <;> simp_all [Evaluation.Emits,Micro.Atom.time])

end FastLDMI.Steps
