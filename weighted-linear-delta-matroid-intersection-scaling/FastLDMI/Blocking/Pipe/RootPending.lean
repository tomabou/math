import FastLDMI.Blocking.Pipe.VisitUnique

/-! The pivots of a failed root comparison are all inside its certified ceiling. These are exactly the speculative marks that become chargeable upon that failure. -/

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
omit [Fintype I]

theorem pending_root (ctx : Context A S L c φ ψ)
    (v : Lane.Ask c.row (L \ S) c.H φ A x y t₀ U) :
    Roof L c.H x y t₀.visited := by
  have g := ctx.scheme
  refine ⟨(v.here g).trans (g.later.trans sdiff_subset),?_⟩
  intro i m a b
  cases v with
  | done => exact fun j n => (notMem_empty _ n).elim
  | @fork k t₁ t₂ V W z p q =>
    have s := test_some z
    have d := a.top b s
    have l : Short c.H (Lane.residue x y k) i :=
      fun _ n u => (Lane.residue_prior s _ n u).trans d
    have j : Short c.H (Lane.pivoting x y k) i := by
      unfold Lane.pivoting
      split
      · exact a
      exact b
    have u := p.top g (Lane.Valid.start g s.last.1)
      (i:=i) ⟨l.erase,tri_short g.upper ((g.roots _ (g.later s.last.1)).2.2.trans d.le)⟩
    have w := q.top g (p.follow g s.last.1) (i:=i)
      ⟨j.erase,tri_short g.upper ((pin_le (p.origin g s.last.1)).trans d.le)⟩
    intro r h
    rcases mem_insert.mp h with rfl|v
    · exact d
    exact (mem_union.mp v).elim (u r) (w r)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
