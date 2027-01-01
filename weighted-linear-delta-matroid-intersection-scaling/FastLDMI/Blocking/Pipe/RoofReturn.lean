import FastLDMI.Blocking.Pipe.RoofChild

/-! The charge bound is inherited on every continuation, even when a successful continuation leaves some of the planned suffix unread. -/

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

theorem roof_win (g : Scheme (L \ S) H φ A)
    (s : Splice b₀ A H k)
    (v : Roof L H (first (L \ S) φ A b₀ k).x (A (first (L \ S) φ A b₀ k).j) R) :
    Roof L H b₀.x (A b₀.j) (insert k R) := by
  refine ⟨insert_subset (mem_sdiff.mp (g.later s.last.1)).1 v.1,?_⟩
  intro i _ a b j m
  have t := (a.mask (U:=b₀.r)).top b s
  rcases mem_insert.mp m with rfl|n
  · exact t
  exact (first_top g s v _ n).trans t

theorem roof_next (g : Scheme (L \ S) H φ A)
    (s : Splice b₀ A H k) (m : k ∈ U)
    (v : Roof L H (first (L \ S) φ A b₀ k).x (A (first (L \ S) φ A b₀ k).j) R)
    (w : Roof L H (second A b₀ k U).x (A (second A b₀ k U).j) V) :
    Roof L H b₀.x (A b₀.j) (insert k (R ∪ V)) := by
  have t := roof_win g s v
  rw [←insert_union]
  refine ⟨union_subset t.1 w.1,?_⟩
  intro i n a b j e
  obtain ⟨x,y⟩ := second_prior g s m a b
  exact (mem_union.mp e).elim (t.2 i n a b j) (w.2 i n x y j)

theorem start_top (g : Scheme (L \ S) H φ A) (s : Split H x y k)
    (v : Roof L H (start (L \ S) φ x y k).x (A (start (L \ S) φ x y k).j) R) :
    Arms.Dag.Top R k :=
  v.2 k s.last.1 (residue_prior s)
    (Prior.column g.upper (g.roots _ (g.later s.last.1)).2.2)

end Lane
end
end FastLDMI.Blocking.Route.Pipe
