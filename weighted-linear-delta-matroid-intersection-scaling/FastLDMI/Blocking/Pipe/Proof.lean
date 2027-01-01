import FastLDMI.Blocking.Pipe.Join

/-! Lifting a single confirmed equality to all aliases of both endpoint names. -/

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
omit [Fintype I]

variable [DecidableEq X]

omit [DecidableEq X] in
theorem through (h : Guide A S L) (g : Valid A S L b₀)
    (l : Names b₀ a₁ x) (r : Names b₀ a₂ y) (d : Bound A S L U x y)
    (v : a₃ ∈ b₀.used) (e : b₀.key a₃ = b₀.key a₁ ∨ b₀.key a₃ = b₀.key a₂) :
    Bound A S L (b₀.joined a₁ a₂ U) (b₀.val a₃) y := by
  have k : Names b₀ a₃ (b₀.val a₃) := ⟨v,rfl⟩
  rcases e with z|z
  · have t := g.known l k z.symm
    exact (t.swap.join h d (g.line l)).join h (g.loop r) (g.line r)
  have t := g.known r k z.symm
  have q := (t.swap.join h d.swap (g.line r)).join h (g.loop l) (g.line l)
  rw [show b₀.joined a₁ a₂ U = b₀.hold a₂ ∪ U ∪ b₀.hold a₁ ∪ U by
    ext;simp only [in_join,mem_union];tauto]
  exact q.join h d (g.line l)

theorem Valid.link (h : Guide A S L) (g : Valid A S L b₀)
    (l : Names b₀ a₁ x) (r : Names b₀ a₂ y) (d : Bound A S L U x y) :
    Valid A S L (b₀.link a₁ a₂ U) := by
  refine ⟨?_,g.lit,?_⟩
  · intro a v
    by_cases m : b₀.key a = b₀.key a₂
    · simpa only [Memo.link,if_pos m] using g.backed _ l.1
    simpa only [Memo.link,if_neg m] using g.backed _ v
  intro a v c w e
  by_cases n : (b₀.link a₁ a₂ U).key a = b₀.key a₁
  · have t := through h g l r d v (hit.mp n)
    have q := through h g l r d w (hit.mp (e.symm.trans n))
    have u := t.join h q.swap (g.line r)
    rw [union_idempotent] at u
    rw [inside (hit.mp n)]
    exact u
  have y := outside (show (b₀.link a₁ a₂ U).key c ≠ b₀.key a₁ from
    fun q => n (e.trans q))
  rw [(outside n).2]
  exact g.bound _ v _ w ((outside n).1.symm.trans (e.trans y.1))

end Memo
end
end FastLDMI.Blocking.Route.Pipe
