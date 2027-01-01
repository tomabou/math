import FastLDMI.Blocking.Pipe.Proxy

/-! A suffix sweep skips already grouped contacts using a single label comparison. Only cleared nonzero rows enter the induction invariant. -/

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

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

def Cleared (U : Finset I) (x : I → K) (M : Finset I) :=
  ∀ j ∈ U, x j ≠ 0 → j ∈ M

def above (U : Finset I) (i : I) := U.filter (i < ·)

theorem Cleared.restore (c : Cleared U x V) :
    ∀ i ∈ L \ V, erase U x i = x i := by
  intro i m
  by_cases k : i ∈ U
  · rw [erase,if_pos k]
    exact (by_contra (fun n => (mem_sdiff.mp m).2 (c i k n)) : x i = 0).symm
  exact if_neg k

omit [LinearOrder I] in
theorem Cleared.mono (c : Cleared U x V) (j : V ⊆ W) :
    Cleared U x W := fun i m n => j (c i m n)

theorem Cleared.insert (c : Cleared U x V) (s : x i ≠ 0 → i ∈ V) :
    Cleared (insert i U) x V := by
  intro j m n
  rcases mem_insert.mp m with rfl|t
  · exact s n
  exact c _ t n

theorem prior (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (m : i ∈ H) (e : j ∈ L) (t : i ≤ j) : j ∈ H := by
  have a : j ∉ S := fun n => (h.prior _ n _ (g.later m)).not_ge t
  exact g.final _ m _ (mem_sdiff.mpr ⟨e,a⟩) t

theorem active (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (m : i ∈ H) (f : x i ≠ 0) (b : Blank H y) :
    Tip S L (erase (above H i) x) y i := by
  have v : erase (above H i) x i ≠ 0 := by simpa [erase,above] using f
  refine ⟨g.later m,⟨(mem_sdiff.mp (g.later m)).1,.inl v,?_⟩,v,b _ m⟩
  intro j u n
  apply le_of_not_gt
  intro t
  have r := prior h g m u t.le
  rcases n with q|q
  · exact q (if_pos (mem_filter.mpr ⟨r,t⟩))
  exact q (b _ r)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
