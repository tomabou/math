import GMP.Refresh.Board

/-!
# From the cumulative Schur entry to the current tree

All terms are indexed by permanent names. The two mixed inner
products may be taken over the whole ground set because every
offset is supported on the changed names.
-/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Refresh GMP.Search GMP.Search.Ordered.Input
open UMP.HI Finset Matrix
open scoped symmDiff

variable {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} (B : h.Bag)
    {y x z : h.Terminal} {u v : Node n m}

noncomputable def lifted (z : h.Terminal) :=
  Refresh.mix B.U (h.stencil z) (B.offset z)

noncomputable def correction (y x : h.Terminal) : Bit :=
  B.offset y ⬝ᵥ h.stencil x + h.stencil y ⬝ᵥ B.offset x +
    h.plate y x + h.stencil y ⬝ᵥ h.K0 *ᵥ h.stencil x

theorem probes (z : h.Terminal) : B.vector z =
    Refresh.probe h.K0 B.U (h.stencil z) (B.offset z) :=
  funext (B.vector_eq z)

theorem dot_offset (z : h.Terminal) (s : SignalSpace n m) :
    Refresh.restrict B.U s ⬝ᵥ Refresh.restrict B.U (B.offset z) = s ⬝ᵥ B.offset z := by
  rw [← dot_inject]
  congr 1
  funext u
  by_cases live : u ∈ B.U
  · simp [inject,Refresh.restrict,live]
  simp [inject,live,show B.offset z u = 0 from not_not.mp fun ne => live (B.offset_mem ne)]

theorem transported (y x : h.Terminal) :
    h.plate y x + B.vector y ⬝ᵥ B.K⁻¹ *ᵥ B.vector x =
    B.lifted y ⬝ᵥ B.current *ᵥ B.lifted x + B.correction y x := by
  have symm : h.K0.transpose = h.K0 := Matrix.ext (fun i j => h.K0_symm j i)
  rw [B.probes,B.probes]
  rw [show B.K = block h.K0 B.U from rfl, B.pivot.residual symm B.regular_K,
    dotProduct_comm (Refresh.restrict B.U (B.offset y)),B.dot_offset,B.dot_offset,
    dotProduct_comm (h.stencil x) (B.offset y)]
  simp only [correction,lifted,add_assoc]

theorem tree_residual
    (eq : B.table y x = h.plate y x +
      ∑ i : ↥B.U, ∑ j : ↥B.U, B.vector y i * B.K⁻¹ i j * B.vector x j) :
    B.table y x = B.lifted y ⬝ᵥ B.current *ᵥ B.lifted x + B.correction y x := by
  rw [eq, ← B.transported]
  simp only [mulVec,dotProduct,mul_sum,mul_assoc]

end GMP.Panels.FrozenChart.Bag
