import Compress
import FactorBounds

/-!
# Three-value certificates

From a point attaining commutative rank, replace one coordinate at a time
by one of three supplied values. Every search branch records a single
index in `Fin 3` for each coordinate. An elimination at the final point
supplies the row and column indices of a maximal nonsingular minor.
-/
set_option autoImplicit false
noncomputable section
open Fintype
namespace SymbolicRank

/-- The entire discrete output is fixed on a program branch. -/
structure Certificate (I J K : Type) where
  rank : ℕ
  rows : Fin rank → J
  cols : Fin rank → K
  labels : I → Fin 3

variable {I J K F : Type} [Field F]

def Certificate.Valid [Fintype I] [Fintype K] (c : Certificate I J K)
    (A : Matrix J K F) (B : I → Matrix J K F) (g : Fin 3 → F) :=
  commRank (pencilMatrix A B) = c.rank ∧
  (value A B (g ∘ c.labels)).rank = c.rank ∧
  ((value A B (g ∘ c.labels)).submatrix c.rows c.cols).det ≠ 0

def hShort (N L : ℕ) := 8192 * (N+1)^7 * (L+1)

namespace Short

theorem eval_height (N L : ℕ) : hEval N L ≤ hShort N L := by
  unfold hEval hShort
  ring_nf
  omega

theorem elim_height (N L : ℕ) : hElim N (hEval N L) ≤ hShort N L := by
  unfold hEval hElim hShort
  ring_nf
  omega

variable [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq K]

theorem coordinate_exists (A : Matrix J K F) (B : I → Matrix J K F)
    (x : I → F) (i : I) (rb : (B i).rank ≤ 2) (g : Fin 3 → F)
    (ig : Function.Injective g) {r : ℕ} (maximal : commRank (pencilMatrix A B) = r)
    (hit : (value A B x).rank = r) :
    ∃ t, (value A B (Function.update x i (g t))).rank = r := by
  let delta : Fin 3 → F := fun t => g t - x i
  have inj : Function.Injective delta := fun _ _ h => ig (sub_left_inj.mp h)
  have big : 2 < (Finset.univ.map (⟨delta,inj⟩ : Fin 3 ↪ F)).card := by simp
  obtain ⟨z,hz,le⟩ := (perturb_matrix (value A B x) (B i) rb).find big
  obtain ⟨t,_,et⟩ := Finset.mem_map.mp hz
  change g t - x i = z at et
  have update : Function.update x i (g t) = x + axisX i z := by
    funext j
    by_cases ji : j = i
    · subst j
      simp [← et]
    · simp [ji]
  refine ⟨t,le_antisymm ?_ ?_⟩
  · rw [← maximal,← pencil_at]
    exact point_le_comm _ _
  · rw [← hit,update,coord_value]
    exact le

end Short

end SymbolicRank
