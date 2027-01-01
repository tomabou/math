import FastLDMI.Blocking.Pipe.Request

/-! All requests of an unchanged suffix can be scheduled without touching the earlier rows. -/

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

omit [Fintype I] in
theorem Scheme.merge (g : Scheme T H φ B) (v : Full T φ U) :
    Scheme T H (repaint U φ) B := by
  refine ⟨g.later,?_,g.upper,g.suffix,g.final⟩
  intro i m
  by_cases a : i ∈ U
  · exact ⟨v.1 (repaint_at a),repaint_eq (repaint_at a) a,repaint_le a⟩
  obtain ⟨n,e,t⟩ := g.roots _ m
  have b : φ i ∉ U := fun q => a (v.2 _ q (in_fiber.mpr ⟨m,e.symm⟩))
  exact ⟨by simpa [repaint,a] using n,by simp [repaint,a,b,e],
    by simpa [repaint,a] using t⟩

namespace Lane
variable {b₀ b₁ b₂ : Lane I K}
omit [Fintype I]

variable [DecidableEq K] {t₀ t₁ t₂ : Tree I}

abbrev Query (I K : Type) := (I → K) × (I → K)

inductive Panel (o : Arms.Dag.Order I) (T H : Finset I) (B : I → I → K) :
    (I → I) → List (Query I K) → List (Tree I) → (I → I) → Prop where
  | nil {φ} : Panel o T H B φ [] [] φ
  | cons {φ ψ x y t U r u} :
      Ask o T H φ B x y t U →
      Panel o T H B (repaint U φ) r u ψ →
      Panel o T H B φ ((x,y)::r) (t::u) ψ

variable {qs rs : List (Query I K)} {ts us : List (Tree I)} {χ : I → I}

theorem Panel.deterministic (p : Panel o T H B φ qs ts ψ)
    (q : Panel o T H B φ qs us χ) : ts = us ∧ ψ = χ := by
  induction p generalizing us χ with
  | nil => cases q;exact ⟨rfl,rfl⟩
  | cons a b ih =>
    cases q with
    | cons c d =>
      obtain ⟨rfl,rfl⟩ := a.deterministic _ _ c
      obtain ⟨rfl,rfl⟩ := ih d
      exact ⟨rfl,rfl⟩

theorem Panel.length (p : Panel o T H B φ qs ts ψ) : ts.length = qs.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Panel.charge (g : Scheme T H φ B) (p : Panel o T H B φ qs ts ψ) :
    (ts.map Tree.splits).sum + (anchors H ψ T).card ≤
      qs.length + (anchors H φ T).card := by
  induction p with
  | nil => simp
  | cons a b ih =>
    have l := a.charge g
    have r := ih (g.merge (a.full g))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    unfold Tree.extra at l
    omega

theorem Panel.work (g : Scheme T H φ B) (p : Panel o T H B φ qs ts ψ) :
    (ts.map Tree.splits).sum ≤ qs.length + H.card := by
  have t : (anchors H φ T).card ≤ H.card := card_le_card inter_subset_right
  have j := p.charge g
  omega

end Lane
end
end FastLDMI.Blocking.Route.Pipe
