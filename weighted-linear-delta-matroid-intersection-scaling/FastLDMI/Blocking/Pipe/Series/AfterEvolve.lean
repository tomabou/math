import FastLDMI.Blocking.Pipe.Series.After

/-! The price and cursor hypotheses follow from the same survivor witness. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

namespace Active
variable {L H J : Finset (Fin N)} {A B E : Table N K} {a b : Fin N → K}

namespace After
variable (p : After A B E S H P U) (du : Route.Dual A S P a b E)
  (s : H ⊆ L) (g : Guide A S R) (rs : Mosaic.PathSet A L S R) (b₀ : Best A S R P a b)

include p du s rs b₀

theorem lives (i : Fin N) (m : i ∈ survivors A E S H P U) :
    Live A E S R P i :=
  surviving du rs s b₀.1 (survived.mp m).2

theorem subset : survivors A E S H P U ⊆ R :=
  fun i m => (p.lives du s rs b₀ i m).mem

theorem lower : survivors A E S H P U \ (S \ P) ⊆ R \ S := by
  have x := p.survives
  exact fun i m => mem_sdiff.mpr ⟨p.subset du s rs b₀ (mem_sdiff.mp m).1,
    (mem_sdiff.mp ((p.labels ▸ sdiff_subset_sdiff x Subset.rfl : _ ⊆ U \ S) m)).2⟩

include g

theorem forward (u : Fin N) (m : u ∈ S \ P) (v : Fin N)
    (n : v ∈ survivors A E S H P U \ (S \ P)) : u < v :=
  g.prior _ (mem_sdiff.mp m).1 _ (p.lower du s rs b₀ n)

theorem guide : Guide B (S \ P) (survivors A E S H P U) := by
  refine ⟨p.upper,p.starts,p.forward du s g rs b₀,?_⟩
  intro i e
  exact (p.paths.2.2.1 i (sdiff_subset_sdiff p.survives Subset.rfl e)).mp
    (mem_sdiff.mp e).1

theorem evolve : Evolve A B E S R P (S \ P) (survivors A E S H P U) := by
  refine ⟨p.guide du s g rs b₀,fun j m h => (mem_sdiff.mp m).2 (mem_sdiff.mp h).1,
    fun i n _ => p.lives du s rs b₀ i n,?_⟩
  intro j v i t m
  rw [if_pos (p.subset du s rs b₀ v)]
  exact p.same _ (survived.mp v).1 (survived.mp v).2 _
    (mem_sdiff.mpr ⟨p.survives t,(mem_sdiff.mp m).2⟩)

theorem backward (j : Fin N) (m : j ∈ U \ (S \ P)) :
    j ∈ L \ S ∧ Mosaic.Backward A B R (survivors A E S H P U) j := by
  rw [p.labels] at m
  obtain ⟨u,z⟩ := mem_sdiff.mp m
  refine ⟨mem_sdiff.mpr ⟨s (mem_sdiff.mp (p.old u)).1,z⟩,?_⟩
  exact Mosaic.backward_of_best b₀ du g.upper b₀.1 (p.subset du s rs b₀)
    (p.lives du s rs b₀) (fun i y => p.same _ (survived.mp y).1 (survived.mp y).2 _ m)

end After

end Active

end
end FastLDMI.Blocking.Tree
