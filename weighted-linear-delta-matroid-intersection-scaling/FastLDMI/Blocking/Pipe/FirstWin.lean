import FastLDMI.Blocking.Pipe.PartBound

/-! If the first traversal wins, all available credit of the skipped sibling is left untouched. -/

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

def Accounted (c : Machine I X) (φ : I → I) (m : Y → ℕ)
    (s : Tape X I K Y) (j : Job I X K) (p : Notice X I K Y) :=
  ∀ {F}, Funded c φ s j F p.paid → Limit c m s F p (part j.tree p.paid)

theorem Opened.win_cost (h : Function.Injective c.ord)
    (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (j : Admitted A S L c φ s₀ j₀) (n : 0 < s₀.spare.length)
    (l : Clean c s₀ j₀.name (j₀.peer c)) (e : j₀.tree = .fork k t₁ t₂)
    (p : Opened A S L c okay φ ψ s₀ j₀ k t₁ p₁)
    (z : Stage s₀ (j₀.load A s₀ k) 1) (r : p₁.reply = .win plan)
    (x : Accounted c φ m (j₀.load A s₀ k) (initialJob A S L c φ ψ s₀ j₀ k t₁) p₁) :
    Accounted c φ m s₀ j₀ (j₀.seal S L c ψ (wonNotice A S L ψ k p₁ plan)) := by
  intro F a
  have b := j.parts e
  have y := Opened.win u ctx j b p z r
  have f : Funded c φ s₀ j₀ F (insert k p₁.paid) :=
    a.sub (Notice.exposed (p₀:=wonNotice A S L ψ k p₁ plan))
  have t := f.lend u ctx j l z y.roof
  have d : Limit c m (j₀.load A s₀ k) (j₀.account A s₀ k F) p₁ (part t₁ p₁.paid) :=
    x (f.initial h u n ctx j l t (mem_insert_self ..) b.split.last.1 (subset_insert ..))
  have w := d.won (A:=A) (S:=S) (L:=L) (ψ:=ψ) (i:=k) r
  have v := w.parent u n l f z y.post (t.active.trans (Report.toVerified p).growth.progress.sub)
  rw [Job.return_win] at v
  have cost := part_left (R:=insert k p₁.paid) e (j.route.count ctx.scheme j.lane)
    (mem_insert_self ..) (subset_insert ..)
  refine (v.weaken (cost.trans (part_sub ?_))).seal y.post (f.active.trans y.growth.progress.sub)
  exact Notice.exposed (p₀:=wonNotice A S L ψ k p₁ plan)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
