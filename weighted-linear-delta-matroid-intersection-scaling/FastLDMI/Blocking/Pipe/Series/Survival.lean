import FastLDMI.Blocking.Pipe.Series.Calendar

/-! Transferring the survivor test across a restricted active domain. -/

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

theorem prior (d : Route.Dual A S P a b E) (i j : Fin N)
    (v : E i ⬝ᵥ A j ≠ 0) :
    ∃ k, (k ∈ P ∨ i=k) ∧ A j k ≠ 0 := by
  obtain ⟨k,_,h⟩ := exists_ne_zero_of_sum_ne_zero v
  obtain ⟨z,f⟩ := mul_ne_zero_iff.mp h
  refine ⟨k,?_,f⟩
  by_cases y : k ∈ P
  · exact Or.inl y
  rw [d.off _ _ y] at z
  exact Or.inr (by_contra fun e => z (if_neg e))

theorem surviving (d : Route.Dual A S P a b E) (r : Mosaic.PathSet A L S R)
    (h : H ⊆ L) (p : P ⊆ R) (z : Live A E S H P u) :
    Live A E S R P u := by
  induction z with
  | source _ e n => exact .source (r.1 e) e n
  | @step i j z m n q f ih =>
    obtain ⟨k,a,w⟩ := prior d i j f
    have v : k ∈ R := a.elim (fun b => p b) (fun b => b ▸ ih.mem)
    exact ih.step ((r.2.2.1 _ (mem_sdiff.mpr ⟨h m,n⟩)).mpr ⟨k,v,w⟩) n q f

theorem crop (r : Mosaic.PathSet A L S R) (q : Prefix A S L H) :
    Prefix A S R (R ∩ H) := by
  refine ⟨inter_subset_left,subset_inter r.1 q.start,?_⟩
  intro i m j n
  obtain ⟨p,d⟩ := mem_sdiff.mp n
  exact q.cut i (sdiff_subset_sdiff inter_subset_right Subset.rfl m)
    j (mem_sdiff.mpr ⟨r.2.1 p,fun k => d (mem_inter.mpr ⟨p,k⟩)⟩)

theorem crop_paths (r : Mosaic.PathSet A L S R) (q : Prefix A S L H) :
    Mosaic.PathSet A H S (R ∩ H) := by
  refine ⟨subset_inter r.1 q.start,inter_subset_right,?_,?_⟩
  · intro i m
    have a := r.2.2.1 i (sdiff_subset_sdiff q.sub Subset.rfl m)
    refine ⟨?_,?_⟩
    · intro y
      obtain ⟨j,h,v⟩ := a.mp (mem_inter.mp y).1
      have d : j ∈ H := by_contra fun n => v (q.cut i m j (mem_sdiff.mpr ⟨r.2.1 h,n⟩))
      exact ⟨j,mem_inter.mpr ⟨h,d⟩,v⟩
    rintro ⟨j,h,v⟩
    exact mem_inter.mpr ⟨a.mpr ⟨j,(mem_inter.mp h).1,v⟩,(mem_sdiff.mp m).1⟩
  exact fun i m j h => r.2.2.2 i (sdiff_subset_sdiff q.sub Subset.rfl m) j (mem_inter.mp h).1

end Active

end
end FastLDMI.Blocking.Tree
