import FastLDMI.Blocking.Pipe.DispatchLog

/-! Uniting two active groups never activates a previously untouched ordinary name. -/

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
omit [Fintype I]

theorem Access.includes (u : Access c T F) (m : a₁ ∈ F) :
    Eligible c.ord c.base T F a₁ := by
  intro i t e
  rw [u.roots _ t (e.symm ▸ m),e]
  exact m

theorem Eligible.fresh (u : Ready A S L c okay s₀) (v : e ∉ s₀.book.used) :
    Eligible c.ord c.base (L \ S) F e :=
  fun _ t f => (v (f ▸ (u.tracks.ordinary _ t).1)).elim

theorem Catalog.link (g : Catalog ord base T F b₀)
    (x : a₁ ∈ b₀.used) (y : a₂ ∈ b₀.used)
    (l : Eligible ord base T F a₁) (r : Eligible ord base T F a₂) :
    Catalog ord base T F (b₀.link a₁ a₂ U) := by
  intro a t p b u v
  by_cases w : (b₀.link a₁ a₂ U).key b = b₀.key a₁
  · rcases hit.mp w with f|f
    · exact g _ x l _ u f
    exact g _ y r _ u f
  have q : (b₀.link a₁ a₂ U).key a ≠ b₀.key a₁ := v ▸ w
  rw [(outside w).1,(outside q).1] at v
  exact g _ t p _ u v

theorem Catalog.commit (g : Catalog ord base T F b₀)
    (x : a₁ ∈ b₀.used) (l : Eligible ord base T F a₁) :
    Catalog ord base T F (commit b₀ a₁ q₀) := by
  cases q₀
  · exact g.link x x l l
  exact g

theorem Catalog.add (g : Catalog ord base T F b₀)
    (h : Valid A S L b₀) (v : e ∉ b₀.used) (p : Eligible ord base T F e) :
    Catalog ord base T F (b₀.add e x) := by
  intro a t r b u z
  rcases mem_insert.mp u with rfl|k
  · exact p
  rw [(old h v k).2.1] at z
  rcases mem_insert.mp t with rfl|m
  · have j := ne_of_mem_of_not_mem (h.backed _ k) v
    simp only [Memo.add,Function.update_self] at z
    exact (j z).elim
  rw [(old h v m).2.1] at z
  exact g _ m r _ k z

end Memo
end
end FastLDMI.Blocking.Route.Pipe
