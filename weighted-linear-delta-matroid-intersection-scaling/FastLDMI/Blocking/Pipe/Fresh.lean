import FastLDMI.Blocking.Pipe.Finite

/-! Every extra split visits a new class of the provisional
palette in force at the start of the request. -/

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


theorem Search.disjoint (g : Scheme T H φ B)
    (p : Search o T H φ B b₀ t₀ U) (a : Valid T H φ b₀) :
    Disjoint t₀.visited b₀.Seats := by
  induction p with
  | done => exact disjoint_empty_left _
  | @fork b k t₁ t₂ V W z p q ih jh =>
    have s : Splice b B H k := test_some z
    have c := a.open g s
    have v := p.valid_second g a s
    have f := p.top g c (a.open_short g s)
    have t := q.top g v (a.close_short g s p.includes)
    have j := ih c
    have y := jh v
    refine disjoint_left.mpr ?_
    intro i m n
    rcases mem_insert.mp m with rfl|r
    · exact (a.fresh g s).2.1 n
    have u := (mem_union.mp r).elim (f i) (t i)
    have w := (mem_union.mp n).resolve_left (fun b => u.asymm (a.late g s _ b))
    by_cases e : B b.j k = 0
    · have d : i ∈ (first T φ B b k).Seats := by
        rw [first_seats,if_pos e];exact mem_union_right _ w
      rcases mem_union.mp r with l|l
      · exact disjoint_left.mp j l d
      exact disjoint_left.mp y l (by rw [second_seats];exact mem_union_right _ (p.includes d))
    exact u.asymm (a.root_lt g s e _ w)

theorem Search.root_distinct (g : Scheme T H φ B)
    (a : Valid T H φ b₀) (s : Splice b₀ B H k)
    (p : Search o T H φ B (first T φ B b₀ k) t₁ U) :
    φ k ∉ t₁.visited.image φ := by
  have c := a.open g s
  have d := (p.disjoint g c).mono_right
    (first_lower : fiber T φ k ⊆ (first T φ B b₀ k).Seats)
  intro m
  obtain ⟨j,t,h⟩ := mem_image.mp m
  exact disjoint_left.mp d t (in_fiber.mpr ⟨g.later ((p.bounds g c).1 t),h⟩)

theorem Search.new (g : Scheme T H φ B)
    (a : Valid T H φ b₀) (s : Splice b₀ B H k)
    (p : Search o T H φ B (first T φ B b₀ k) t₁ U)
    (q : Search o T H φ B (second B b₀ k U) t₂ V) :
    Disjoint (t₂.visited.image φ) (U.image φ) := by
  have c := p.valid_second g a s
  have d := (q.disjoint g c).mono_right
    (show U ⊆ (second B b₀ k U).Seats by rw [second_seats];exact subset_union_right)
  exact (p.full (a.open g s)).color_zero d ((q.bounds g c).1.trans g.later)

theorem Search.visit_subset (g : Scheme T H φ B)
    (p : Search o T H φ B b₀ t₀ U) (a : Valid T H φ b₀) :
    t₀.visited ⊆ U := by
  rw [p.report]
  exact (clustered ((p.bounds g a).1.trans g.later)).trans subset_union_right

end Lane
end
end FastLDMI.Blocking.Route.Pipe
