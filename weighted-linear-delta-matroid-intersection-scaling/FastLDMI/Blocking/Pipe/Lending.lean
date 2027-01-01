import FastLDMI.Blocking.Pipe.Ownership

/-! All ordinary labels needed by earlier rows remain in scope during a temporary substitution. -/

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

theorem Rich.loan (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (v : Stage s₀ s₁ n₀) (n : e ∈ s₁.book.used)
    (r : Rich c φ s₀ F R) (p : c.proxy s₀ a₁ = none)
    (lower : ∀ i ∈ c.H, c.ord i = a₁ → Arms.Dag.Top R i) :
    Rich c φ s₁ (Memo.loan F a₁ e) R := by
  refine ⟨insert_subset_iff.mpr ⟨n,(erase_subset ..).trans (r.active.trans v.progress.sub)⟩,?_⟩
  intro i t z
  have w := u.diag.later z
  have h : ∀ j ∈ L \ S, j ≤ i → c.ord j ≠ a₁ := by
    intro j q b f
    exact (not_lt.mpr b) (lower _ (u.local p q f) f _ t)
  have b := u.diag.roots _ w
  have d := ctx.scheme.roots _ w
  exact ⟨lend (r.cover _ t z).1 (h _ b.1 b.2.2),
    lend (r.cover _ t z).2 (h _ d.1 d.2.2)⟩

theorem Ready.unclaimed (u : Ready A S L c okay s₀)
    (p : e ∉ s₀.book.used) : c.proxy (s₀.write e μ x false) e = none := by
  rw [Machine.unclaimed]
  intro a t
  have b := (u.known a t).1
  have z : s₀.book.key a ≠ e := ne_of_mem_of_not_mem (u.valid.backed _ b) p
  change (s₀.book.add e x).key a ≠ (s₀.book.add e x).key e
  rw [(old u.valid p b).2.1]
  simpa only [add,Function.update_self] using z

theorem Clean.write (u : Ready A S L c okay s₀) (n : e ∉ s₀.book.used)
    (r : a₂ ∈ s₀.book.used) (p : Clean c s₀ a₁ a₂) :
    Clean c (s₀.write e μ x false) e a₂ := by
  have a : s₀.book.key a₂ ≠ e := ne_of_mem_of_not_mem (u.valid.backed _ r) n
  refine ⟨?_,u.unclaimed n,?_⟩
  · change (s₀.book.add e x).key e ≠ (s₀.book.add e x).key a₂
    rw [(old u.valid n r).2.1]
    simpa only [add,Function.update_self] using a.symm
  rw [Machine.unclaimed]
  intro b t
  change (s₀.book.add e x).key b ≠ (s₀.book.add e x).key a₂
  rw [(old u.valid n (u.known _ t).1).2.1,(old u.valid n r).2.1]
  exact Machine.unclaimed.mp p.2.2 _ t

end Memo
end
end FastLDMI.Blocking.Route.Pipe
