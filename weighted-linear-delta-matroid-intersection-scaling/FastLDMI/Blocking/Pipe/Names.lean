import FastLDMI.Blocking.Pipe.Dispatch

/-! The same provisional set may be rebuilt at a later stage from its pivot names alone. -/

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

theorem Ask.report (p : Ask o T H φ B x y t₀ U) :
    U = cluster T φ t₀.visited := by
  cases p with
  | done => simp [cluster,Tree.visited]
  | fork z a b =>
    rw [b.report,follow_seats,a.report,start_seats,Tree.visited]
    rw [cluster_insert,cluster_union,union_assoc]

theorem Ask.here (g : Scheme T H φ B) (p : Ask o T H φ B x y t₀ U) :
    t₀.visited ⊆ H := by
  cases p with
  | done => exact empty_subset _
  | fork z a b =>
    have m := (test_some z).last.1
    exact insert_subset m (union_subset (a.bounds g (Valid.start g m)).1
      (b.bounds g (a.follow g m)).1)

theorem Ask.distinct (g : Scheme T H φ B) (p : Ask o T H φ B x y t₀ U) :
    (t₀.visited.image φ).card = t₀.splits := by
  cases p with
  | done => simp [Tree.visited,Tree.splits]
  | @fork k t₁ t₂ V W z a b =>
    have m := (test_some z).last.1
    have c := Valid.start (x:=x) (y:=y) g m
    have d := a.follow g m
    have h : Disjoint (t₁.visited.image φ) ((start T φ x y k).Seats.image φ) :=
      c.full.color_zero (a.disjoint g c) ((a.bounds g c).1.trans g.later)
    have e : φ k ∉ t₁.visited.image φ := disjoint_left.mp h.symm
      (mem_image_of_mem _ (by rw [start_seats];exact self_fiber (g.later m)))
    have j : insert k t₁.visited ⊆ (follow V x y k).Seats := by
      rw [follow_seats]
      exact insert_subset (a.origin g m) (a.visit_subset g c)
    have f : Disjoint (insert (φ k) (t₁.visited.image φ)) (t₂.visited.image φ) := by
      rw [←image_insert]
      exact (d.full.color_zero (b.disjoint g d)
        ((b.bounds g d).1.trans g.later)).symm.mono_left (image_mono _ j)
    rw [Tree.visited,←insert_union,image_union,image_insert,
      card_union_of_disjoint f,card_insert_of_notMem e,a.count g c,b.count g d,Tree.splits]
    omega

end Lane
end
end FastLDMI.Blocking.Route.Pipe
