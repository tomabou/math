import FastLDMI.Blocking.Pipe.View

/-! Rejoining the two possible continuations on a lane. The final restoration touches only the earlier right-hand class. -/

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

theorem second_agrees (p : (first (L \ S) φ A b₀ k).Seats ⊆ U)
    (v : U ⊆ W) :
    ∀ i ∈ L \ W, (if A b₀.j k = 0 then b₀.x else A b₀.j) i =
      pivoting b₀.screen (A b₀.j) k i := by
  intro i m
  unfold pivoting
  split
  · next e =>
    have z : i ∉ b₀.r := by
      intro n
      apply (mem_sdiff.mp m).2
      apply v
      apply p
      rw [first_seats,if_pos e]
      exact mem_union_right _ n
    simp [screen,erase,z]
  rfl

theorem Align.win (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (a : Valid (L \ S) H φ b₀) (c : Align A S L b₀ U V)
    (s : Splice b₀ A H k)
    (r : Correct A S L (A k) (residue b₀.screen (A b₀.j) k) R (.win π₀))
    (q : Arms.Dag.Top R k) :
    Correct A S L b₀.x (A b₀.j) (insert k R) (.win (.add k π₀)) :=
  ((joins h g s).success h r q).unerase h c.ry (h.field _ a.mem) c.right

theorem Align.next (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (a : Valid (L \ S) H φ b₀) (c : Align A S L b₀ U V)
    (s : Splice b₀ A H k) (f : (first (L \ S) φ A b₀ k).Seats ⊆ M)
    (r : Correct A S L (A k) (residue b₀.screen (A b₀.j) k) R (.loss W))
    (u : M ⊆ W)
    (z : Correct A S L (second A b₀ k M).x (A (second A b₀ k M).j) N r₀) :
    Correct A S L b₀.x (A b₀.j) (insert k (R ∪ N))
      (unmask V (revise L W (residue b₀.screen (A b₀.j) k) r₀)) := by
  have m : k ∈ M := f (first_lower (self_fiber (g.later s.last.1)))
  have b := (joins h g s).resume h r (u m) (u (at_pin m)) (secondary z)
    (second_agrees f u)
  exact b.unerase h c.ry (h.field _ a.mem) c.right

end Lane
end
end FastLDMI.Blocking.Route.Pipe
