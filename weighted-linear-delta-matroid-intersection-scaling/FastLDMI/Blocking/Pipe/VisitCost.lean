import FastLDMI.Blocking.Pipe.FirstLoss

/-! Credit theorem for an entire deterministic interior replay, including every skipped subtree. -/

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

theorem Funded.before (r : Funded c φ s₀ j₀ F (j₀.seal S L c ψ p₀).paid) :
    Funded c φ s₀ j₀ F p₀.paid := r.sub (Notice.exposed (p₀:=p₀))

theorem Visit.accounted (g : Deck.Good A S L c.H okay step)
    (meter : Deck.Meters step okay m) (h : Function.Injective c.ord)
    (ctx : Context A S L c φ ψ) (p : Visit A S L c step φ ψ s₀ j₀ p₀)
    (u : Ready A S L c okay s₀) (j : Admitted A S L c φ s₀ j₀)
    (n : units j₀.tree ≤ s₀.spare.length) : Accounted c φ m s₀ j₀ p₀ := by
  induction p with
  | @skip s b v o R t w =>
    intro F a
    have d := j.bypass g u w
    have r := w.limit (a₃:=b.peer c) g meter h u a.left a.right a.before.toRich
    exact (r.weaken ((show 1 ≤ 2 by decide).trans part_pos)).seal d.post (a.active.trans d.growth.progress.sub)
  | @empty s b _ _ z =>
    intro F a
    have r : Limit c m s F (b.empty s) (part b.tree (b.seal S L c ψ (b.empty s)).paid) :=
      (Limit.idle (a₁:=b.name) (R:=∅) (s₀:=s)).relabel rfl rfl rfl
    exact r.seal u a.active
  | @flat s b e μ v o R t q f z l w =>
    intro F a
    have r := j.flat_cost g meter h ctx u q f z l w a.before
    exact r.weaken part_pos
  | win l e p r ih =>
    have a := j.parts e
    have m := (units_pos _).trans_le n
    obtain ⟨d,t,b⟩ := j.open u ctx a m
    have u₁ := room_first e n t
    intro F
    exact Opened.win_cost h u ctx j m l e (p.valid g ctx d b u₁) t r (ih d b u₁)
  | cont l e p r q ih jh =>
    have a := j.parts e
    have m := (units_pos _).trans_le n
    obtain ⟨d,t,b⟩ := j.open u ctx a m
    have u₁ := room_first e n t
    have v := p.valid g ctx d b u₁
    have f := Report.toVerified v
    have y := Opened.next u ctx j a v t r
    have u₂ := room_second e n t f.growth
    have z := q.valid g ctx f.post y u₂
    intro F
    exact Opened.cont_cost h u ctx j m l e v t r (p.retired r) z
      (ih d b u₁) (jh f.post y u₂)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
