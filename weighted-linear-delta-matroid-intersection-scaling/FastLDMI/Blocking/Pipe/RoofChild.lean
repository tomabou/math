import FastLDMI.Blocking.Pipe.Roof

/-! The only branch that adds a pivot has both unsuppressed endpoints strictly earlier than that pivot. -/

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

variable {r₀ r₁ r₂ : Reply I K} {π₀ : Plan I K}

namespace Lane
variable {b₀ b₁ b₂ : Lane I K}
variable [DecidableEq K] {t₀ t₁ t₂ : Tree I}
omit [Fintype I]

theorem residue_prior (s : Split H x y i) :
    Prior H (residue x y i) i := by
  rcases s with ⟨q,r⟩|r
  · simp only [residue,pivoting,waiting,if_pos q]
    exact fun _ m n => r.under m n
  simp only [residue,pivoting,waiting,if_neg r.2.1]
  exact fun _ m n => r.under m n

theorem first_prior (g : Scheme (L \ S) H φ A)
    (s : Splice b₀ A H k) :
    Prior H (first (L \ S) φ A b₀ k).x k ∧
    Prior H (A (first (L \ S) φ A b₀ k).j) k := by
  have t := Prior.column (H:=H) g.upper (g.roots _ (g.later s.last.1)).2.2
  by_cases q : A b₀.j k = 0
  · have f := Prior.lower s.last q
    simp only [first,if_pos q,pair]
    split
    · exact ⟨t,f⟩
    exact ⟨f,t⟩
  have f := residue_prior (show Split H b₀.screen (A b₀.j) k from s)
  simp only [residue,pivoting,waiting,if_neg q] at f
  simp only [first,if_neg q]
  exact ⟨f,t⟩

theorem second_prior (g : Scheme (L \ S) H φ A)
    (s : Splice b₀ A H k) (m : k ∈ U)
    (a : Prior H b₀.x i) (b : Prior H (A b₀.j) i) :
    Prior H (second A b₀ k U).x i ∧ Prior H (A (second A b₀ k U).j) i := by
  have p := (a.mask (U:=b₀.r)).top b s
  have u := Prior.column (H:=H) g.upper ((pin_le m).trans p.le)
  unfold second
  split
  · exact ⟨a,u⟩
  exact ⟨b,u⟩

theorem first_top (g : Scheme (L \ S) H φ A)
    (s : Splice b₀ A H k)
    (v : Roof L H (first (L \ S) φ A b₀ k).x (A (first (L \ S) φ A b₀ k).j) R) :
    Arms.Dag.Top R k :=
  v.2 _ s.last.1 (first_prior g s).1 (first_prior g s).2

end Lane
end
end FastLDMI.Blocking.Route.Pipe
