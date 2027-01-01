import FastLDMI.Tier.Trial.Solve
import FastLDMI.Forward.Pivot

/-!
# Projecting the common principal pivot to the new physical graph

The mandatory coordinates solve the auxiliary equations uniquely.
Pivoting exchanges all those equations at the same time. Their new
position entries are all zero, so reading only the physical block
already gives the post-exchange relation.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trial
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier
noncomputable section
open Material
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V}
  {C D : Fin m → Prop} {E T : Finset (Fin n)} {w u a : Fin n} {i : Fin m}
  {R S : Grid (Fin m) (Fin n) K} {G G' : Sq K (m+n)}
  {L B : Sq K m} {v : Batch.Frame V K} {P : Packet (Fin m) K}

variable {L₀ : Finset V} {A : Polar.Change (Fin m) K}
  {E₀ : Finset (Fin (k+k))} {G₀ G₁ : Square K m k}
  {i₀ j₀ : Fin k}

variable {D₀ J₀ : Finset (Fin m)} {b h : Fin m}
  {Y₀ : Rect K k (GridSize m k)} {W₀ : Rect K k m}

variable {S₀ T₀ B₀ C₀ ε : ℝ} {g : Kernels} {N M₀ u₀ : ℕ}

structure Projection (A : Polar.Change (Fin m) K) (D : Finset (Fin m)) (Y : Sq K m) : Prop where
  alt : Alt Y
  horizontal : ∀ x, mom (A *ᵥ x) = 0 →
    mom (turn K D *ᵥ x) = Y *ᵥ pos (turn K D *ᵥ x)

variable {x : H (Fin m) → K} {y : Fin n → K}

theorem swapped (a : Fits R E x y) (D : Finset (Fin m)) :
    swapOn (D.disjSum E) (joined x y) (R *ᵥ joined x y) =
      joined (turn K D *ᵥ x) 0 := by
  ext j
  cases j with
  | inl i => simp [joined,turn_position,swapOn,a.phys]
  | inr i =>
    by_cases t : i ∈ E
    · simp [swapOn,t,a.aux i t,joined]
    simp [joined,swapOn,t,a.support i t]

theorem projection (g : Pull R E A) (p : Pivot R (D₀.disjSum E) S) (b : Alt S) :
    Projection A D₀ (Frontier.core S) := by
  refine ⟨core_alt b,fun x d => ?_⟩
  obtain ⟨t,y⟩ := (g.solution x).mp d
  have z := p (joined x t)
  change S *ᵥ swapOn (D₀.disjSum E) (joined x t) (R *ᵥ joined x t) =
    swapOn (D₀.disjSum E) (R *ᵥ joined x t) (joined x t) at z
  rw [swapped y] at z
  ext i
  rw [← core_mv, z,turn_momentum]
  simp [swapOn,y.phys,joined]

theorem Projection.horizontal_map (p : Projection A D₀ B)
    {Z : Polar.Change (Fin m) K} (a : Iso A)
    (v : IsUnit L.det) (d : Z * A = screen L B * turn K D₀) : Horizontal Z := by
  intro x t
  obtain ⟨y,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr a.unit) x
  rw [mulVec_mulVec,d,← mulVec_mulVec,screen_zero v]
  exact p.horizontal _ t

theorem packed_reg :
    Reg G (Schur.mask (marks D₀ E)) ↔ Reg (Pending.decode G) (D₀.disjSum E) := by
  constructor
  · exact Forward.regular finSumFinEquiv (by intro i; rw [mem_marks,Equiv.symm_apply_apply])
  intro t
  have u := Forward.regular finSumFinEquiv.symm (mem_marks D₀ E) t
  simpa [Pending.decode,submatrix_submatrix] using u

theorem packed_alt (t : Alt (Pending.decode G)) : Alt G := by
  have u := Forward.alternating finSumFinEquiv.symm t
  simpa [Pending.decode,submatrix_submatrix] using u

theorem packed_pivot (p : Pivot G (Schur.mask (marks D₀ E)) G') :
    Pivot (Pending.decode G) (D₀.disjSum E) (Pending.decode G') :=
  Forward.transport finSumFinEquiv (by intro i; rw [mem_marks,Equiv.symm_apply_apply]) p

theorem packed_result (g : Pull (Pending.decode G) E A) {z : Bool × Sq K (m+n)}
    (p : PivotResult G (marks D₀ E) z) :
    (z.1 = true ↔ Shows (A * graph D₀ 0) ∅) ∧
    (z.1 = true → Projection A D₀ (Frontier.core (Pending.decode z.2))) := by
  exact ⟨p.regular.trans (packed_reg.trans (g.regular _)),
    fun t => projection g (packed_pivot (p.swap t))
      (Pending.decode_alt (p.alternating (packed_alt g.alt) t))⟩

end
end FastLDMI.Tier.Trial
