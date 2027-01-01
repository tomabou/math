import FastLDMI.Blocking.Pipe.Borrow

/-! Authentication of terminal and skipped suffix comparisons, with precisely their original provisional debts. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}

theorem Admitted.returned (g : Deck.Good A S L c.H okay step)
    (u : Ready A S L c okay s₀) (j : Admitted A S L c φ s₀ j₀)
    (h : j₀.tree = .leaf) (z : j₀.test c L ≠ none) (n : s₀.spare = e :: μ)
    (w : FlatRun c L step (j₀.wipe s₀ e μ) e (j₀.peer c) s₁ ans R tr) :
    Verified A S L c okay s₀ j₀.lane.x (A j₀.lane.j) 2
      (j₀.returned c s₁ ans R tr) := by
  obtain ⟨a,t,b⟩ := j.wipe u z n
  have r := t.names (j.peer u)
  have q := (w.valid g a b r (j.flat h)).notice b r tr
  exact ⟨q.post,t.chain q.growth,q.correct.unerase u.guide j.align.ry
    (u.guide.field _ j.lane.mem) j.align.right,
    q.roof.change (fun _ _ m _ => m.mask) (fun _ _ _ m => m)⟩

theorem Admitted.bypass (g : Deck.Good A S L c.H okay step)
    (u : Ready A S L c okay s₀) (j : Admitted A S L c φ s₀ j₀)
    (w : Bypass c L step s₀ j₀.name (j₀.peer c) s₁ ans R tr) :
    Verified A S L c okay s₀ j₀.lane.x (A j₀.lane.j) 0
      (Notice.out s₁ (j₀.peer c) ans R tr) :=
  (w.valid g u j.name (j.peer u)).notice j.name (j.peer u) tr

def Job.seal (j : Job I X K) (S L : Finset I) (c : Machine I X)
    (ψ : I → I) (p : Notice X I K Y) :=
  (p.seal (L \ S) ψ j.name (j.peer c) j.left j.right).retire j.tree.visited

theorem Admitted.seal (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (j : Admitted A S L c φ s₀ j₀)
    (p : Verified A S L c okay s₀ j₀.lane.x (A j₀.lane.j) c₀ p₀)
    (v : c₀ ≤ units j₀.tree) :
    Issued A S L c okay φ s₀ j₀ (j₀.seal S L c ψ p₀) :=
  ((p.inc v).confirm j.name (j.peer u)
    (j.route.receipt u.guide ctx.scheme j.lane ctx.truth ctx.shadow j.align p.correct)).retire
      (j.route.visit_subset ctx.scheme j.lane) (j.pending ctx)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
