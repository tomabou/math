import FastLDMI.Blocking.Pipe.TransitVisit

/-! Selecting labels of the outer comparison. The temporary residue has no ordinary identity. -/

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

variable {courier : Courier step} {base : I → I} {δ : Deck I X}

theorem SuppliedNames.active_first (u : Ready A S L c okay s₀)
    (n : s₀.spare = e :: μ) (t : Stage s₀ (q.load s₀ e μ k) 1)
    (r : SuppliedNames c φ s₀ q F R) (v : k ∈ R) (z : k ∈ c.H) (w : V ⊆ R) :
    ActiveJob c (L \ S) φ (q.load s₀ e μ k) (q.first (L \ S) φ ψ e k t₁) F V :=
  ⟨(r.toRich.stage t).sub w,Eligible.fresh u (u.spare n),(r.cover _ v z).2⟩

theorem SuppliedNames.active_second (ctx : Context A S L c φ ψ)
    (h : Access c (L \ S) F) (r : SuppliedNames c φ s₀ q F R)
    (z : Division A (L \ S) c φ q k t₁ t₂)
    (t : Stage s₀ s₁ n₀)
    (d : k ∈ R) (v : t₁.visited ⊆ R) (w : V ⊆ R) :
    ActiveJob c (L \ S) φ s₁ (q.second (L \ S) φ k t₁ t₂ W) F V := by
  have g := z.split.last.1
  have m := (z.left.bounds ctx.scheme (Lane.Valid.start ctx.scheme g)).1
  have a : Marked c F (q.firstSet (L \ S) φ k t₁) := by
    rw [Argument.firstSet,Lane.start_seats]
    exact (Marked.of_fiber ctx.scheme g (r.cover _ d g).2).union (r.toRich.cluster ctx.scheme v m)
  refine ⟨(r.toRich.stage t).sub w,h.includes ?_,a _ (pin_minimal (z.contact ctx.scheme))⟩
  simp only [Argument.second]
  split
  · exact r.x
  exact r.y

theorem SuppliedNames.close (h : Access c (L \ S) F)
    (v : SuppliedNames c φ s₀ q F R)
    (p : Verified A S L c okay s₀ q.x q.y n₀ p₀)
    (s : Transit c (L \ S) F courier s₀ p₀.next n₁)
    (l : n₁ ≤ p₀.visits + part q.tree (q.seal S L ψ p₀).paid) :
    let r := q.seal S L ψ p₀
    Transit c (L \ S) F courier s₀ r.next (r.visits + part q.tree r.paid) :=
  s.seal (p₀:=p₀) p.post (p.growth.progress.sub (v.active v.x))
    (p.growth.progress.sub (v.active v.y)) (h.includes v.x) (h.includes v.y) l

end Memo
end
end FastLDMI.Blocking.Route.Pipe
