import FastLDMI.Blocking.Pipe.Series.PeriodSpec

/-! The reachable set of a fixed upper-triangular table, including any dormant columns. -/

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

inductive Found (A : Table N K) (L S : Finset (Fin N)) : Fin N → Prop where
  | start {i} : i ∈ S → Found A L S i
  | step {i j} : Found A L S i → j ∈ L \ S → A j i ≠ 0 → Found A L S j

def reachable (A : Table N K) (L S : Finset (Fin N)) : Finset (Fin N) := by
  classical
  exact univ.filter (Found A L S)

theorem found : u ∈ reachable A L S ↔ Found A L S u := by
  classical
  simp [reachable]

theorem paths (o : Tri A) (s : S ⊆ L) : Mosaic.PathSet A L S (reachable A L S) := by
  refine ⟨fun _ h => found.mpr (.start h),?_,?_,?_⟩
  · intro i e
    cases found.mp e with
    | start h => exact s h
    | step _ h => exact (mem_sdiff.mp h).1
  · intro j m
    refine ⟨?_,fun ⟨_,r,e⟩ => found.mpr (.step (found.mp r) m e)⟩
    intro e
    cases found.mp e with
    | start h => exact ((mem_sdiff.mp m).2 h).elim
    | step h _ w => exact ⟨_,found.mpr h,w⟩
  intro i _ j _ h
  exact lt_of_not_ge fun k => h (o _ _ k)

theorem incoming (o : Tri A) (w : Works A S P a b) (e : u ∈ P \ S) :
    ∃ j ∈ P, j < u ∧ A u j ≠ 0 := by
  obtain ⟨Z,d⟩ := w.dual o
  have m : Z u ⬝ᵥ A u ≠ 0 := by rw [d.via _ _ e,if_pos rfl];exact one_ne_zero
  obtain ⟨j,_,h⟩ := exists_ne_zero_of_sum_ne_zero m
  have v := (mul_ne_zero_iff.mp h).2
  exact ⟨j,by_contra fun n => (mul_ne_zero_iff.mp h).1 (d.support
    (mem_sdiff.mp e).1 j n),lt_of_not_ge fun k => v (o _ _ k),v⟩

theorem visible (o : Tri A) (w : Works A S P a b) (q : P ⊆ L)
    (r : Mosaic.PathSet A L S R) : P ⊆ R := by
  by_contra e
  obtain ⟨i,m,h⟩ := (P \ R).exists_min_image id (sdiff_nonempty.mpr e)
  obtain ⟨p,n⟩ := mem_sdiff.mp m
  have y : i ∉ S := fun g => n (r.1 g)
  obtain ⟨j,g,l,v⟩ := incoming o w (mem_sdiff.mpr ⟨p,y⟩)
  have b : j ∈ R := by_contra fun z => l.not_ge (h j (mem_sdiff.mpr ⟨g,z⟩))
  exact n ((r.2.2.1 i (mem_sdiff.mpr ⟨q p,y⟩)).mpr ⟨j,b,v⟩)

end Active

end
end FastLDMI.Blocking.Tree
