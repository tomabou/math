import FastLDMI.Blocking.Pipe.Series.Survival

/-! An expanded physical pivot can discard entire touched bands. Any remaining copies of pivot rows have zero outgoing values. -/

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

def survivors (A E : Table N K) (S H P U : Finset (Fin N)) : Finset (Fin N) := by
  classical
  exact U.filter (Live A E S H P)

theorem survived : u ∈ survivors A E S H P U ↔ u ∈ U ∧ Live A E S H P u := by
  classical
  exact mem_filter

structure After (A B E : Table N K) (S H P U : Finset (Fin N)) : Prop where
  old : U ⊆ H \ P
  sources : S \ P ⊆ U
  gone : ∀ i, Live A E S H P i → i ∉ U → ∀ j, E i ⬝ᵥ A j = 0
  same : ∀ i ∈ U, Live A E S H P i → ∀ j ∈ U \ S, B j i = E i ⬝ᵥ A j
  upper : Tri B

namespace After
variable (p : After A B E S H P U)
include p

theorem labels : U \ (S \ P) = U \ S := by
  ext i
  simp only [mem_sdiff]
  have f : i ∈ U → i ∉ P := fun m => (mem_sdiff.mp (p.old m)).2
  tauto

theorem starts : S \ P ⊆ survivors A E S H P U := by
  intro i m
  have t := p.sources m
  exact survived.mpr ⟨t,.source (mem_sdiff.mp (p.old t)).1
    (mem_sdiff.mp m).1 (mem_sdiff.mp m).2⟩

theorem survives : survivors A E S H P U ⊆ U := fun _ m => (survived.mp m).1

theorem paths : Mosaic.PathSet B U (S \ P) (survivors A E S H P U) := by
  refine ⟨p.starts,p.survives,?_,fun i _ j _ d => lt_of_not_ge fun e => d (p.upper _ _ e)⟩
  rw [p.labels]
  intro j h
  constructor
  · intro a
    cases (survived.mp a).2 with
    | source _ y => exact ((mem_sdiff.mp h).2 y).elim
    | @step i j l _ _ _ w =>
      have u : i ∈ U := by_contra (fun n => w (p.gone i l n j))
      exact ⟨i,survived.mpr ⟨u,l⟩,by rw [p.same _ u l _ h];exact w⟩
  rintro ⟨i,m,w⟩
  obtain ⟨u,l⟩ := survived.mp m
  obtain ⟨v,z⟩ := mem_sdiff.mp h
  obtain ⟨a,b⟩ := mem_sdiff.mp (p.old v)
  exact survived.mpr ⟨v,l.step a z b (by rw [←p.same _ u l _ h];exact w)⟩

end After

end Active

end
end FastLDMI.Blocking.Tree
