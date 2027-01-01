import FastLDMI.Blocking.Pipe.Initial

/-! The second child bases its right representative on the first child's entire provisional set. -/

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

namespace Lane
variable {b₀ b₁ b₂ : Lane I K}
omit [Fintype I]

variable [DecidableEq K] {t₀ t₁ t₂ : Tree I}

theorem Valid.start (g : Scheme T H φ B) (m : k ∈ H) :
    Valid T H φ (start T φ x y k) := by
  exact solo g m _

theorem Search.origin (g : Scheme T H φ B) (m : k ∈ H)
    (p : Search o T H φ B (start T φ x y k) t₁ U) : k ∈ U := by
  apply p.includes
  rw [start_seats]
  exact self_fiber (g.later m)

theorem Search.follow (g : Scheme T H φ B) (m : k ∈ H)
    (p : Search o T H φ B (start T φ x y k) t₁ U) :
    Valid T H φ (follow U x y k) := by
  exact ⟨Full.empty,p.full (Valid.start g m),disjoint_empty_left _,pin_minimal (p.origin g m),
      fun _ v => (notMem_empty _ v).elim,fun _ _ _ _ v => (notMem_empty _ v).elim⟩

theorem Ask.full (g : Scheme T H φ B) (p : Ask o T H φ B x y t₀ U) : Full T φ U := by
  cases p with
  | done => exact ⟨empty_subset _,fun _ m => by simp at m⟩
  | fork z a b => exact b.full (a.follow g (test_some z).last.1)

theorem Ask.charge (g : Scheme T H φ B) (p : Ask o T H φ B x y t₀ U) :
    t₀.extra + (anchors H (repaint U φ) T).card ≤ (anchors H φ T).card := by
  have u := p.full g
  cases p with
  | done =>
    have e : repaint (∅ : Finset I) φ = φ := by funext i;simp [repaint]
    simp [Tree.extra,Tree.splits,e]
  | @fork k t₁ t₂ W V z a b =>
    have m := (test_some z).last.1
    have i := a.charge g (Valid.start g m)
    have j := b.flow g (a.follow g m)
    rw [follow_seats] at j
    have d : W ⊆ U := by simpa only [follow_seats] using b.includes
    have n := changed g u ⟨k,d (a.origin g m)⟩
    rw [Tree.extra,Tree.splits]
    omega

end Lane
end
end FastLDMI.Blocking.Route.Pipe
