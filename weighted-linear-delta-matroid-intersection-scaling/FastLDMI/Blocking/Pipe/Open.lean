import FastLDMI.Blocking.Pipe.Lane

/-! Rank-two branches introduce a new ordinary class. -/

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


theorem ordinary (g : Tri B) (a : Full T φ U) (b : Full T φ V) (d : Disjoint U V)
    (m : Minimal U i) (n : Minimal V j) (h : j ≤ i) :
    Valid T H φ (⟨U,B i,V,j⟩ : Lane I K) :=
  ⟨a,b,d,n,fun _ x => h.trans (m.2 _ x),fun _ _ v _ p =>
    lt_of_not_ge (fun q => v (g _ _ ((m.2 _ p).trans q)))⟩

theorem sorted (g : Tri B) (a : Full T φ U) (b : Full T φ V) (d : Disjoint U V)
    (m : Minimal U i) (n : Minimal V j) :
    Valid T H φ (pair B U i V j) := by
  unfold pair
  split
  · exact ordinary g a b d m n ‹_›
  exact ordinary g b a d.symm n m (le_of_not_ge ‹_›)

omit [Field K] in
theorem pair_seats :
    (pair B U i V j).Seats = U ∪ V := by
  unfold pair
  split <;> simp [Seats,union_comm]

theorem solo (g : Scheme T H φ B) (v : k ∈ H) (x : I → K) :
    Valid T H φ (⟨∅,x,fiber T φ k,φ k⟩ : Lane I K) :=
  ⟨.empty,fiber_full ..,disjoint_empty_left _,g.root (g.later v),by simp,
    fun _ _ _ _ h => (notMem_empty _ h).elim⟩

variable [DecidableEq K]

theorem Valid.open (g : Scheme T H φ B) (a : Valid T H φ b₀) (s : Splice b₀ B H k) :
    Valid T H φ (first T φ B b₀ k) := by
  have n := a.fresh g s
  unfold first
  split
  · exact sorted g.upper (fiber_full ..) a.right
      (n.2.2.mono_right subset_union_right) (g.root (g.later n.1)) a.early
  exact solo g n.1 _

theorem first_seats :
    (first T φ B b₀ k).Seats =
      fiber T φ k ∪ (if B b₀.j k = 0 then b₀.r else ∅) := by
  unfold first
  split
  · exact pair_seats
  simp [Seats]

theorem first_lower : fiber T φ k ⊆ (first T φ B b₀ k).Seats := by
  rw [first_seats];exact subset_union_left

theorem first_upper :
    (first T φ B b₀ k).Seats ⊆ fiber T φ k ∪ b₀.r := by
  rw [first_seats]
  split
  · exact Subset.rfl
  exact union_subset_union Subset.rfl (empty_subset _)

end Lane
end
end FastLDMI.Blocking.Route.Pipe
