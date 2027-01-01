import FastLDMI.Blocking.Pipe.Lending

/-! Charging a screened leaf. The erased input and its saved original are linked to the same peer on a loss. -/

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
variable {q : Argument I X K}

variable {F G E B₀ : Finset X} {m : Y → ℕ} {n₀ n₁ : ℕ}

theorem Outcome.repay
    (p : Outcome A S L c okay s₀ s₁ e (j₀.peer c) x y ans R c₀)
    (z : (j₀.seal S L c ψ (j₀.returned c s₁ ans R tr)).reply = .loss W) :
    (j₀.seal S L c ψ (j₀.returned c s₁ ans R tr)).next.book.key e =
      (j₀.seal S L c ψ (j₀.returned c s₁ ans R tr)).next.book.key j₀.name := by
  cases ans with
  | some => contradiction
  | none =>
    exact (hit.mpr (.inr p.result.1)).trans (hit.mpr (.inl rfl)).symm

theorem Admitted.flat_cost (g : Deck.Good A S L c.H okay step)
    (meter : Deck.Meters step okay m) (h : Function.Injective c.ord)
    (ctx : Context A S L c φ ψ) (u : Ready A S L c okay s₀)
    (a : Admitted A S L c φ s₀ j₀)
    (p : Clean c s₀ j₀.name (j₀.peer c)) (b : j₀.tree = .leaf)
    (v : j₀.test c L ≠ none) (n : s₀.spare = e :: μ)
    (t : FlatRun c L step (j₀.wipe s₀ e μ) e (j₀.peer c) s₁ ans R tr)
    (l : Funded c φ s₀ j₀ F R) :
    Limit c m s₀ F (j₀.seal S L c ψ (j₀.returned c s₁ ans R tr)) 2 := by
  obtain ⟨d,z,x⟩ := a.wipe u v n
  have r := z.names (a.peer u)
  have q := t.valid g d x r (a.flat b)
  have i := a.returned g u b v n t
  have rich := l.toRich.loan u ctx z x.1 p.2.1 (fun _ w f => l.paid a u i.roof w f)
  have pr := p.write (μ:=μ) (x:=j₀.lane.screen) u (u.spare n) (l.active l.right)
  have w := t.limit (a₃:=j₀.peer c) g meter h d loan_mem (lend l.right p.distinct.symm)
    rich pr x r (a.flat b)
  have j : Limit c m (j₀.wipe s₀ e μ) (loan F j₀.name e)
      (j₀.returned c s₁ ans R tr) 1 :=
    w.relabel rfl (by cases ans <;> rfl) rfl
  refine Limit.reclaim u z rfl l.active l.left (u.spare n) p.2.1
    (n₁:=1) ?_ (fun _ v => q.repay v)
  exact j.seal q.post (rich.active.trans q.growth.progress.sub)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
