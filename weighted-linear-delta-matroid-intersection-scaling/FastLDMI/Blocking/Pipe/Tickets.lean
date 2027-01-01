import FastLDMI.Blocking.Pipe.Fresh

/-! No suffix consultation can introduce two different
representatives strictly earlier than its own block. -/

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

theorem Search.count (g : Scheme T H φ B)
    (p : Search o T H φ B b₀ t₀ U) (a : Valid T H φ b₀) :
    (t₀.visited.image φ).card = t₀.splits := by
  induction p with
  | done => simp [Tree.visited,Tree.splits]
  | @fork b k t₁ t₂ V W z p q ih jh =>
    have s : Splice b B H k := test_some z
    have c := a.open g s
    have d := p.new g a s q
    have r : k ∈ V := p.includes (first_lower (self_fiber (g.later s.last.1)))
    have f : Disjoint (insert (φ k) (t₁.visited.image φ)) (t₂.visited.image φ) :=
      d.symm.mono_left (insert_subset (mem_image_of_mem _ r) (image_mono _ (p.visit_subset g c)))
    rw [Tree.visited,←insert_union,image_union,image_insert,
      card_union_of_disjoint f,card_insert_of_notMem (p.root_distinct g a s),
      ih c,jh (p.valid_second g a s),Tree.splits]
    omega

theorem Search.inside (g : Scheme T H φ B)
    (p : Search o T H φ B b₀ t₀ U) (a : Valid T H φ b₀)
    (n : t₀.visited.Nonempty) : b₀.Seats ⊆ H := by
  have v : b₀.j ∈ H := by
    cases p with
    | done => exact (not_nonempty_empty n).elim
    | fork z => exact a.active g (test_some z)
  exact Minimal.whole g a.full ⟨mem_union_right _ a.early.1,a.room⟩ v

theorem Search.left_at_most_one (g : Scheme T H φ B)
    (p : Search o T H φ B b₀ t₀ U) (a : Valid T H φ b₀) :
    (t₀.visited.image φ \ H).card ≤ 1 := by
  induction p with
  | done => simp [Tree.visited]
  | @fork b k t₁ t₂ V W z p q ih jh =>
    have s : Splice b B H k := test_some z
    have c := a.open g s
    have d := p.valid_second g a s
    have m : φ k ∈ (first T φ B b k).Seats := first_lower (g.root (g.later s.last.1)).1
    have u := p.visit_subset g c
    have e := p.full c
    rw [Tree.visited,image_insert,image_union]
    by_cases n : t₂.visited.Nonempty
    · have v : V ⊆ H := by
        have r := q.inside g d n
        rw [second_seats] at r
        exact subset_union_right.trans r
      have f : insert (φ k) (t₁.visited.image φ) ⊆ H :=
        insert_subset (v (p.includes m)) (by
          intro i t;obtain ⟨j,r,rfl⟩ := mem_image.mp t;exact v (e.fixed g (u r)))
      rw [←insert_union,union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr f,empty_union]
      exact jh d
    rw [not_nonempty_iff_eq_empty.mp n,image_empty,union_empty]
    by_cases l : t₁.visited.Nonempty
    · have t : φ k ∈ H := p.inside g c l m
      have e : insert (φ k) (t₁.visited.image φ) \ H = t₁.visited.image φ \ H := by
        ext i
        simp only [mem_sdiff,mem_insert]
        grind
      rw [e]
      exact ih c
    rw [not_nonempty_iff_eq_empty.mp l,image_empty]
    exact (card_le_card sdiff_subset).trans (by simp)

end Lane
end
end FastLDMI.Blocking.Route.Pipe
