import FastLDMI.Conjugate.Blend

open Matrix Finset
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Conjugate
open Polar Arbor Unroll Replay
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D : Finset V} {A B L N G F O : Matrix V V K} {i j : V}
  {n k t : ℕ} {s E : Fin k → Event V K} {o : Event V K} {w : Path P D s}

theorem transformed (h : Pivot A D B) (l : Split D L) (u : IsUnit L.det)
    (v : IsUnit (Ground.turn D L).det) :
    Pivot (Table.inBasis L A) D (Table.inBasis (Ground.turn D L) B) := by
  intro z
  let x := L⁻¹ *ᵥ z
  let y := A *ᵥ x
  let G := Ground.turn D L
  have a : z = L *ᵥ x := by rw [show L *ᵥ x = z from by
    unfold x; rw [mulVec_mulVec,mul_nonsing_inv _ u,one_mulVec]]
  have b : Table.inBasis L A *ᵥ z = (L⁻¹)ᵀ *ᵥ y := by
    rw [Table.inBasis,← mulVec_mulVec,← mulVec_mulVec]
  have p : B *ᵥ swapOn D x y = swapOn D y x := h x
  have f : (G⁻¹)ᵀ * Gᵀ = 1 := by rw [← transpose_mul,mul_nonsing_inv _ v,transpose_one]
  change Table.inBasis G B *ᵥ swapOn D z (Table.inBasis L A *ᵥ z) =
    swapOn D (Table.inBasis L A *ᵥ z) z
  rw [b,a,← exch l]
  change Table.inBasis G B *ᵥ (G *ᵥ swapOn D x y) = _
  rw [Table.inBasis,← mulVec_mulVec,← mulVec_mulVec,mulVec_mulVec _ G⁻¹ G,
    nonsing_inv_mul _ v,one_mulVec,p,← back l u x y]
  change (G⁻¹)ᵀ *ᵥ (Gᵀ *ᵥ _) = _
  rw [mulVec_mulVec,f,one_mulVec]

theorem unique (p : Pivot A D B) (s : Pivot A D F) (a : Alt A) (b : Alt B) : F = B := by
  have z := (p.symm a b).comp s
  rw [show D ∆ D = ∅ by simp] at z
  ext i j
  have t := congrFun (z (LDMI.basis j)) i
  simpa using t

theorem invertible (p : Pivot A D B) : Reg A D :=
  p.transport D (by simp [reg_empty])

theorem neg_basis (L A : Matrix V V K) : -Table.inBasis L (-A) = Table.inBasis L A := by
  rw [Table.inBasis,Matrix.mul_neg,Matrix.neg_mul,neg_neg];rfl

end
end FastLDMI.Conjugate
