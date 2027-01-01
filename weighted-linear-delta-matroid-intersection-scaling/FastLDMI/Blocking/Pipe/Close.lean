import FastLDMI.Blocking.Pipe.Short

/-! The provisional color returned by the first child is wholly
disjoint from the other input class of the second child. -/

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


theorem Valid.late (g : Scheme T H φ B) (a : Valid T H φ b₀) (s : Splice b₀ B H k) :
    ∀ j ∈ b₀.l, k < j := by
  intro j m
  rcases s.last.2.1 with t|t
  · have n : k ∉ b₀.r := fun n => t (if_pos n)
    exact a.low _ s.last.1 (fun u => t ((if_neg n).trans u)) j m
  exact lt_of_not_ge fun v => t (g.upper _ _ ((a.prior _ m).trans v))

theorem Valid.root_lt (g : Scheme T H φ B) (a : Valid T H φ b₀) (_s : Splice b₀ B H k)
    (t : B b₀.j k ≠ 0) : ∀ j ∈ b₀.r, k < j :=
  fun _ m => lt_of_not_ge fun q => t (g.upper _ _ ((a.early.2 _ m).trans q))

theorem separated (v : Full T φ U) (_a : Full T φ V)
    (n : Arms.Dag.Top R k) (r : R ⊆ T)
    (d : Disjoint U V) (w : ∀ j ∈ U, k < j) :
    Disjoint U (V ∪ cluster T φ R) := by
  refine disjoint_union_right.mpr ⟨d,disjoint_left.mpr ?_⟩
  intro i m t
  obtain ⟨j,l,f⟩ := mem_image.mp (in_cluster.mp t).2
  exact (n _ l).asymm (w j (v.2 _ m (in_fiber.mpr ⟨r l,f⟩)))

variable [DecidableEq K]

theorem Valid.close (g : Scheme T H φ B) (a : Valid T H φ b₀) (s : Splice b₀ B H k)
    (n : Arms.Dag.Top R k) (r : R ⊆ T)
    (e : U = (first T φ B b₀ k).Seats ∪ cluster T φ R)
    (z : Full T φ U) :
    Valid T H φ (second B b₀ k U) := by
  have m := a.fresh g s
  have w : k ∈ U := by
    rw [e];exact mem_union_left _ (first_lower (self_fiber (g.later m.1)))
  have b : Minimal U (pin U k) := by
    rw [Pipe.pin,dif_pos ⟨k,w⟩]
    exact ⟨min'_mem _ _,fun _ q => min'_le _ _ q⟩
  unfold second
  split
  · next v =>
    have l := a.late g s
    refine ⟨a.left,z,?_,b,fun _ q => (pin_le w).trans (l _ q).le,a.low⟩
    rw [e]
    apply separated a.left (a.open g s).full n r _ l
    rw [first_seats,if_pos v]
    exact disjoint_union_right.mpr ⟨m.2.2.symm.mono_left subset_union_left,a.apart⟩
  next v =>
    have l := a.root_lt g s v
    refine ⟨a.right,z,?_,b,fun _ q => (pin_le w).trans (l _ q).le,?_⟩
    · rw [e]
      apply separated a.right (a.open g s).full n r _ l
      rw [first_seats,if_neg v,union_empty]
      exact m.2.2.symm.mono_left subset_union_right
    exact fun _ _ q _ t => lt_of_not_ge fun j => q (g.upper _ _ ((a.early.2 _ t).trans j))

end Lane
end
end FastLDMI.Blocking.Route.Pipe
