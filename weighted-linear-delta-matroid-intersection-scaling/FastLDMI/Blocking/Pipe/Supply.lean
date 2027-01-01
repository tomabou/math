import FastLDMI.Blocking.Pipe.VisitCost

/-! The caller supplies names from outside the suffix and all ordinary roots charged to this comparison. -/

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
omit [Fintype I]

structure SuppliedNames (c : Machine I X) (φ : I → I) (s : Tape X I K Y)
    (q : Argument I X K) (F : Finset X) (R : Finset I) : Prop extends Rich c φ s F R where
  x : q.a ∈ F
  y : q.b ∈ F
  a : Outside c q.a
  b : Outside c q.b

theorem SuppliedNames.sub (r : SuppliedNames c φ s₀ q F R) (v : V ⊆ R) :
    SuppliedNames c φ s₀ q F V := ⟨r.toRich.sub v,r.x,r.y,r.a,r.b⟩

theorem SuppliedNames.before (r : SuppliedNames c φ s₀ q F (q.seal S L ψ p₀).paid) :
    SuppliedNames c φ s₀ q F p₀.paid := r.sub (Notice.exposed (p₀:=p₀))

theorem SuppliedNames.owns (r : SuppliedNames c φ s₀ q F R) :
    q.lender k ∈ F ∧ Outside c (q.lender k) := by
  unfold Argument.lender
  split
  · exact ⟨r.y,r.b⟩
  exact ⟨r.x,r.a⟩

theorem Clean.lender (p : Clean c s₀ q.a q.b) :
    c.proxy s₀ (q.lender k) = none := by
  unfold Argument.lender
  split
  · exact p.2.2
  exact p.2.1

theorem SuppliedNames.extend (u : Ready A S L c okay s₀)
    (ctx : Context A S L c φ ψ) (p : Clean c s₀ q.a q.b)
    (t : Stage s₀ (q.load s₀ e μ k) 1)
    (r : SuppliedNames c φ s₀ q F R) :
    Rich c φ (q.load s₀ e μ k) (loan F (q.lender k) e) R :=
  r.toRich.loan u ctx t (mem_insert_self ..) p.lender
    (fun _ m z => ((r.owns (k:=k)).2 _ m z).elim)

theorem SuppliedNames.first (u : Ready A S L c okay s₀)
    (ctx : Context A S L c φ ψ) (p : Clean c s₀ q.a q.b)
    (n : s₀.spare = e :: μ) (t : Stage s₀ (q.load s₀ e μ k) 1)
    (r : SuppliedNames c φ s₀ q F R) (v : k ∈ R) (z : k ∈ c.H) (w : V ⊆ R) :
    Funded c φ (q.load s₀ e μ k) (q.first (L \ S) φ ψ e k t₁)
      (loan F (q.lender k) e) V :=
  ⟨(r.extend u ctx p t).sub w,loan_mem,((r.extend u ctx p t).cover _ v z).2,
    fun _ y f => (u.outside (u.spare n) _ y f).elim⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
