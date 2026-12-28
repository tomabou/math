import GMP.Refresh.Switch

/-!
# Two-probe identity for an arbitrary principal pivot

The left side is the Schur entry. The mixed terms on the right
also account for old probe coordinates that have left their old
side of the fundamental matrix.
-/

namespace GMP.Refresh

open GMP.Graphic Matrix Finset

variable {V : Type} [DecidableEq V] [Fintype V]
  {K L : Mat V V} {U : Finset V}

omit [Fintype V] in
theorem restrict_change (U : Finset V) (s : Vec V) (r : Vec ↥U) :
    restrict U (s + inject U r) = restrict U s + r := by
  funext i
  simp [restrict,inject,i.property]

variable {s h : Vec V} {r : Vec ↥U}

theorem probe_change (eq : block K U *ᵥ r = probe K U s h) :
    restrict U (K *ᵥ (s + inject U r)) = restrict U h := by
  rw [mulVec_add]
  change restrict U (K *ᵥ s) + restrict U (K *ᵥ inject U r) = _
  rw [multiply_inject,eq,probe]
  funext i
  simp only [Pi.add_apply,← add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem change (eq : block K U *ᵥ r = probe K U s h) :
    mix U (s + inject U r) (K *ᵥ (s + inject U r)) = mix U s h := by
  funext i
  by_cases hi : i ∈ U
  · rw [mix,mix,ite_eq_left hi,ite_eq_left hi]
    exact congrFun (probe_change eq) ⟨i,hi⟩
  simp [mix,hi,inject]

theorem Swaps.rewrite (swap : Swaps K L U) (sym : K.transpose = K)
    (eq : block K U *ᵥ r = probe K U s h) (y g : Vec V) :
    mix U y g ⬝ᵥ L *ᵥ mix U s h =
      y ⬝ᵥ K *ᵥ s + probe K U y g ⬝ᵥ r + restrict U g ⬝ᵥ restrict U s +
        restrict U y ⬝ᵥ restrict U h := by
  rw [← change eq,swap,dot_mix,probe_change eq,restrict_change,
    mulVec_add,dotProduct_add,dotProduct_mulVec y K (inject U r),← mulVec_transpose,
    sym,dot_inject,probe,add_dotProduct,dotProduct_add]
  abel

theorem Swaps.residual (swap : Swaps K L U) (sym : K.transpose = K)
    (reg : (block K U).det ≠ 0) (s h y g : Vec V) (M : Bit) :
    M + probe K U y g ⬝ᵥ (block K U)⁻¹ *ᵥ probe K U s h =
      mix U y g ⬝ᵥ L *ᵥ mix U s h +
      restrict U g ⬝ᵥ restrict U s + restrict U y ⬝ᵥ restrict U h + M + y ⬝ᵥ K *ᵥ s := by
  have eq : block K U *ᵥ ((block K U)⁻¹ *ᵥ probe K U s h) = probe K U s h := by
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr reg),one_mulVec]
  rw [swap.rewrite sym eq]
  have cancel : ∀ a b c d e : Bit, e + b = a + b + c + d + c + d + e + a := by decide
  exact cancel _ _ _ _ _

end GMP.Refresh
