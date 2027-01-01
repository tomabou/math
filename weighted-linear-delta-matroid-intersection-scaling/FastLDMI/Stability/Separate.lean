import FastLDMI.Stability.Character

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle Arbor
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P : Input V K} {C : V → Prop} {h i j : V} {q : V → ℤ} {L M : Matrix V V K}
  {c : V → Bool} {τ : Twig V K} {x : Bed V K} {a : V → Twig V K} {l t : ℤ}
  {e : U → V} {k : U} {f : V → K}

theorem leaf_cut (inv : Function.Involutive P.mate) (v : Arbor.Real P C h q L τ)
    (u : C i) (w : C j) (d : i ≠ j) (b : P.mate i ≠ j) :
    ∃ c, Cut P C i j c ∧ Small C c τ (depth i j τ) := by
  induction v with
  | point p => exact (d (((p.singleton _).mp u).trans ((p.singleton _).mp w).symm)).elim
  | pair p =>
    rcases (p.two _).mp u with rfl|rfl <;> rcases (p.two _).mp w with rfl|rfl
    · exact (d rfl).elim
    · exact (b rfl).elim
    · exact (b (inv _)).elim
    · exact (d rfl).elim
  | @fork C h q L l f x M a p ch ih =>
    rw [depth]
    split
    · rename_i n
      obtain ⟨c,g,t⟩ := ih i u ⟨u,rfl⟩ ⟨w,n.symm⟩
      refine ⟨c,⟨g.1,g.2.1,fun z ht => (g.2.2 _ ht).1⟩,?_⟩
      intro r s y
      rw [depth]
      split
      · rename_i e
        obtain ⟨j₀,z⟩ := inside g y e
        rw [j₀]
        exact add_le_add_right (t _ _ z) _
      exact add_le_add_right (depth_nonneg ..) _
    · rename_i n
      obtain ⟨c,z,t⟩ := cut_children inv p.low u n
      refine ⟨c,z,fun r s y => ?_⟩
      rw [depth,if_neg (t r s y)]

theorem best_cut {X : Store V K} (inv : Function.Involutive P.mate) (v : Forest P C X L)
    (u : C i) (w : C j) (d : i ≠ j) (b : P.mate i ≠ j) :
    ∃ c, Cut P C i j c ∧ Bound C c X (joint X i j) := by
  rw [joint]; split
  · rename_i n
    obtain ⟨c,g,t⟩ := leaf_cut inv (v.stored i u) ⟨u,rfl⟩ ⟨w,n.symm⟩ d b
    refine ⟨c,⟨g.1,g.2.1,fun z ht => (g.2.2 _ ht).1⟩,?_⟩
    intro r s y
    rw [joint]
    split
    · rename_i e
      obtain ⟨j₀,z⟩ := inside g y e
      rw [j₀]
      exact t _ _ z
    exact depth_nonneg ..
  rename_i n
  obtain ⟨c,z,t⟩ := cut_children inv v.toSurface u n
  refine ⟨c,z,fun r s y => ?_⟩
  rw [joint,if_neg (t r s y)]

end
end FastLDMI.Stability
