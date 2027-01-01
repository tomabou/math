import NetOps
import ElimHeight

/-!
# Computing a new centre

Compute D = 1 - XC, find K by elimination, and form C' = CK, a' = aK.
Then b' = b + C'Xb and h = a'Xb use only one further matrix-vector
product and one dot product. On the singular branch the inverse is
never used.
-/

set_option autoImplicit false
noncomputable section
open Matrix Fintype
namespace SymbolicRank
variable {I F : Type} [Field F]

def blockVec : Space I F ≃ₗ[F] (I × Bool → F) where
  toFun := entryV
  invFun y i := (y (i,false),y (i,true))
  left_inv _ := rfl
  right_inv := by intro y; funext i; rcases i with ⟨i,_|_⟩ <;> rfl
  map_add' x y := funext (entryV_add x y)
  map_smul' t x := funext (entryV_smul t x)

variable [DecidableEq I] [Fintype I]

def blockMat : Module.End F (Space I F) ≃ₐ[F] Matrix (I × Bool) (I × Bool) F :=
  (blockVec.conjAlgEquiv F).trans LinearMap.toMatrixAlgEquiv'

theorem blockMat_entry (A : Module.End F (Space I F)) (i j : I × Bool) :
    blockMat A i j = entryV (A (coordV F j)) i := by
  have eq : blockVec.symm (Pi.single j (1:F)) = coordV F j := by
    apply blockVec.injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    exact (Pi.single_apply _ _ _).trans (entryV_coordV _ _).symm
  change entryV (A (blockVec.symm _)) i = _
  rw [eq]

theorem blockMat_vec (A : Module.End F (Space I F)) (v : Space I F) :
    blockMat A *ᵥ entryV v = entryV (A v) := by
  change (LinearMap.toMatrix' (blockVec.conj A)) *ᵥ (blockVec v) = blockVec (A v)
  rw [LinearMap.toMatrix'_mulVec,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]

theorem blockMat_netC (p : Net I F) : blockMat p.C = netC p :=
  Matrix.ext (blockMat_entry p.C)

theorem blockMat_D (p : Net I F) (z : I → F) (i j : I × Bool) :
    blockMat (p.D z) i j = (if i = j then 1 else 0) - z i.1 * netC p i j := by
  rw [Net.D,map_sub, map_one, Matrix.sub_apply, Matrix.one_apply,blockMat_entry]
  change _ - entryV (X z (p.C (coordV F j))) i = _
  rcases i with ⟨i,_|_⟩ <;> rfl

theorem blockMat_ok (p : Net I F) (z : I → F) :
    IsUnit (blockMat (p.D z)) ↔ p.OK z := isUnit_map_iff _ _

theorem blockMat_K {p : Net I F} {z : I → F} (ok : p.OK z) :
    (blockMat (p.D z))⁻¹ = blockMat (p.K z) := by
  apply Matrix.inv_eq_right_inv
  rw [← map_mul,Net.DK ok,map_one]

theorem movedC (p : Net I F) (z : I → F) :
    netC p * blockMat (p.K z) = netC (p.move z) := by
  rw [← blockMat_netC,← map_mul,← blockMat_netC]
  rfl

theorem movedA (p : Net I F) (z : I → F) :
    netA p ᵥ* blockMat (p.K z) = netA (p.move z) := by
  funext j
  change (∑ i, netA p i * blockMat (p.K z) i j) = p.a (p.K z (coordV F j))
  simp only [blockMat_entry, netA]
  exact (at_coordV p.a _).symm

theorem movedB (p : Net I F) (z : I → F) :
    entryV p.b + netC (p.move z) *ᵥ entryV (X z p.b) = entryV (p.move z).b := by
  rw [← blockMat_netC,blockMat_vec]
  exact funext fun i => (entryV_add _ _ i).symm

theorem movedH (p : Net I F) (z : I → F) :
    (∑ i, netA (p.move z) i * entryV (X z p.b) i) = p.h z :=
  (at_coordV (p.move z).a (X z p.b)).symm

def moveHeight (M b : ℕ) := 10^8 * (M+1)^10 * (b+1)

namespace Move
def hPrep (b : ℕ) := 1 + (b+b+1) + 1
def hProd (d b : ℕ) := 1 + d * (b + hElim d (hPrep b) + 2)
def hLast (d b : ℕ) := 1 + d * (hProd d b + (b+b+1) + 2)
def hWhole (d b : ℕ) := hElim d (hPrep b) + hProd d b + hLast d b + hPrep b

theorem hBound {d M : ℕ} (hd : d ≤ 2*M) (b : ℕ) :
    hWhole d b ≤ moveHeight M b := by
  have mono : hWhole d b ≤ hWhole (2*M) b := by
    unfold hWhole hLast hProd hElim
    gcongr
  apply mono.trans
  unfold hWhole hLast hProd hPrep hElim moveHeight
  ring_nf
  omega

end Move
end SymbolicRank
