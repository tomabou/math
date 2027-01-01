import FastLDMI.Blocking.Pipe.Intake

/-! Extending the active set with external names cannot introduce additional eligible ordinary roots. -/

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

theorem Eligible.extend (h : Eligible ord base T F a₁) (v : F ⊆ G) :
    Eligible ord base T G a₁ := fun _ m e => v (h _ m e)

theorem Reportable.extend (u : Ready A S L c okay s₀)
    (s : Reportable c (L \ S) F s₀ courier) (v : Licensed c (L \ S) F a₁) :
    Reportable c (L \ S) (insert a₁ F) s₀ courier := by
  refine ⟨⟨?_,?_⟩,s.ords⟩
  · intro a m f b n r
    have k : Eligible c.ord c.base (L \ S) F a :=
      fun _ t z => v.protect (u.diag.roots _ t).1 (f _ t z)
    exact (s.catalog _ m k _ n r).extend (subset_insert ..)
  intro a x y
  obtain ⟨m,t,p⟩ := s.sent a x y
  exact ⟨m,t,fun _ n e => mem_insert_of_mem (p _ n e)⟩

theorem Reportable.admit (u : Ready A S L c okay s₀)
    (s : Reportable c (L \ S) F s₀ courier) (v : Licensed c (L \ S) F a₁) :
    Reportable c (L \ S) (insert a₁ F) (s₀.admit a₁ x) courier := by
  unfold Tape.admit
  have z := s.extend u v
  split
  · exact z
  next n =>
    have a := z.catalog.add (x:=x) u.valid n (Eligible.fresh u n)
    exact ⟨z.toLedger.next u.known (Persists.add u.valid n) a Subset.rfl,z.ords⟩

theorem local_fixed (u : Scheme T c.H φ A) (v : Licensed c T F a₁) :
    localNames c T (insert a₁ F) φ = localNames c T F φ := by
  ext i
  simp only [localNames,mem_filter]
  refine and_congr_right fun t => ⟨v.protect ?_,mem_insert_of_mem⟩
  exact u.later (anchors_mem.mp t).2

end Memo
end
end FastLDMI.Blocking.Route.Pipe
