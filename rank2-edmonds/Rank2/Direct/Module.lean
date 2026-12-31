import Rank2.Direct.Class

/-! Elementary linear properties of the annihilating rows. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K} {s : Support m} {i j : Fin m}
local notation "T" => Line m
open Internal
variable {v u a b : Line m → K} {e r : Line m}

theorem quiet_zero (B : Matrix T T K) (D : Matrix T J K) : Quiet B D 0 := by
  simp [Quiet,Silent,Matrix.map_zero]

theorem Quiet.add (hv : Quiet B D v) (hu : Quiet B D u) : Quiet B D (v+u) := by
  have he : replicateRow Unit (v+u) = replicateRow Unit v + replicateRow Unit u := rfl
  unfold Quiet Silent at *
  dsimp only at *
  rw [he,Matrix.map_add _ (map_add _),Matrix.add_mul,Matrix.add_mul,hv,hu,zero_add]

theorem Quiet.scale (hv : Quiet B D v) (d : K) : Quiet B D (d • v) := by
  let f := liftHom m K
  have he : (replicateRow Unit (d • v)).map f = (f d) • (replicateRow Unit v).map f := by
    ext p j; simp
  unfold Quiet Silent at *
  dsimp only at *
  rw [he,Matrix.smul_mul,Matrix.smul_mul,hv,smul_zero]

theorem quiet_sum {H : Type} (l : Finset H) (v : H → T → K)
    (h : ∀ i ∈ l, Quiet B D (v i)) : Quiet B D (∑ i ∈ l, v i) := by
  classical
  induction l using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact quiet_zero _ _
  | @insert i l hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem silent_flip (h : Silent A B D) : Silent Dᵀ Bᵀ Aᵀ := by
  let f := liftHom m K
  let Z := res (Bᵀ.map f) (scales (vars m K))
  have hz : Resolves (B.map f) (scales (vars m K)) Zᵀ := by
    have he := of_regular (good Bᵀ)
    constructor
    · simpa only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.diagonal_transpose,
        Matrix.transpose_transpose,scales,Matrix.mul_assoc] using!
        congrArg Matrix.transpose he.right
    · simpa only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.diagonal_transpose,
        Matrix.transpose_transpose,scales,Matrix.mul_assoc] using!
        congrArg Matrix.transpose he.left
  have he := congrArg Matrix.transpose (h.test f (vars m K) hz)
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero,
    ← Matrix.mul_assoc] at he
  exact he

theorem silent_swap : Silent A B D ↔ Silent Dᵀ Bᵀ Aᵀ :=
  ⟨silent_flip,fun h => by simpa only [Matrix.transpose_transpose] using silent_flip h⟩

end Rank2.Reach
