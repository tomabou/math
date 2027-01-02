import NR15.Tier.Projection
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Recover the original odd columns after one principal pivot.
The signs here are the two negative signs used in NR53.SpinRoot.
The inverse after dropping the extra coordinate works simultaneously
on the linear subspace cut out by the extra-coordinate equation. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Matrix Finset
variable {F I U : Type} [Field F] [DecidableEq I] [Fintype I]

/-- The one-sided pivot equations, stated in the original global labels. -/
def Pivot (A B : Matrix I I F) (X : List I) : Prop :=
  ∀ i j, (∑ k, (if k ∈ X then A i k else (Pi.single i (1 : F) : I → F) k) * B k j) =
    if j ∈ X then (Pi.single i (1 : F) : I → F) j else A i j

def readPivot (X : List I) (B : Matrix I I F) : (I → F) →ₗ[F] I → F where
  toFun z i := if i ∈ X then -(B *ᵥ z) i else z i
  map_add' x y := by
    ext i
    by_cases h : i ∈ X <;> simp [mulVec_add, h, add_comm]
  map_smul' t x := by
    ext i
    by_cases h : i ∈ X <;> simp [mulVec_smul, h]

variable {A B : Matrix I I F} {X : List I}

theorem Pivot.graph (p : Pivot A B X) (z : I → F) (i : I) :
    (A *ᵥ readPivot X B z) i = if i ∈ X then -z i else (B *ᵥ z) i := by
  let L : Matrix I I F := Matrix.of fun i k => if k ∈ X then A i k else (Pi.single i (1 : F) : I → F) k
  let R : Matrix I I F := Matrix.of fun i k => if k ∈ X then (Pi.single i (1 : F) : I → F) k else A i k
  have e : L * B = R := by ext i j; exact p i j
  have e' : (R *ᵥ z) i - (L *ᵥ (B *ᵥ z)) i = 0 := by
    rw [mulVec_mulVec, e, sub_self]
  let y : I → F := fun k => if k ∈ X then -z k else (B *ᵥ z) k
  change _ = y i
  rw [← sub_eq_zero]
  calc
    _ = (A *ᵥ readPivot X B z) i - (Pi.single i (1 : F) : I → F) ⬝ᵥ y := by
      rw [single_dotProduct, one_mul]
    _ = (R *ᵥ z) i - (L *ᵥ (B *ᵥ z)) i := by
      change A i ⬝ᵥ _ - _ = R i ⬝ᵥ z - L i ⬝ᵥ (B *ᵥ z)
      rw [dotProduct, dotProduct, dotProduct, dotProduct, ← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      by_cases h : k ∈ X
      · simp [y, L, R, readPivot, h, sub_eq_add_neg, add_comm]
      · simp [y, L, R, readPivot, h]
    _ = 0 := e'

theorem Pivot.recover (p : Pivot A B X) (z : I → F) :
    readPivot X A (readPivot X B z) = z := by
  ext i
  by_cases h : i ∈ X
  · change (if i ∈ X then -(A *ᵥ readPivot X B z) i else _) = _
    rw [ite_eq_left h, p.graph, ite_eq_left h, neg_neg]
  · simp [readPivot, h]

def forgetTrial (F I : Type) [Field F] : (Option I → F) →ₗ[F] I → F where
  toFun z i := z (some i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def insertZero (F I : Type) [Field F] : (I → F) →ₗ[F] Option I → F where
  toFun z := fun i => Option.elim i 0 z
  map_add' _ _ := by ext i; cases i <;> simp
  map_smul' _ _ := by ext i; cases i <;> simp

omit [Fintype I] [DecidableEq I] in
theorem insert_forget {z : Option I → F} (h : z none = 0) :
    insertZero F I (forgetTrial F I z) = z := by
  ext i
  cases i with
  | none => exact h.symm
  | some i => rfl

section Trial
variable {K N : Matrix (Option I) (Option I) F} {J : List (Option I)}
  {E : (U → F) →ₗ[F] Option I → F} {R : (Option I → F) →ₗ[F] U → F}

def oddDecode (J : List (Option I)) (N : Matrix (Option I) (Option I) F)
    (E : (U → F) →ₗ[F] Option I → F) : (U → F) →ₗ[F] I → F :=
  (forgetTrial F I).comp ((readPivot J N).comp E)

def oddEncode (J : List (Option I)) (K : Matrix (Option I) (Option I) F)
    (R : (Option I → F) →ₗ[F] U → F) : (I → F) →ₗ[F] U → F :=
  R.comp ((readPivot J K).comp (insertZero F I))

theorem Pivot.odd_left (p : Pivot K N J) (hit : none ∈ J)
    (ret : ∀ z, R (E z) = z) {z : U → F} (zero : (N *ᵥ E z) none = 0) :
    oddEncode J K R (oddDecode J N E z) = z := by
  have h : readPivot J N (E z) none = 0 := by simp [readPivot, hit, zero]
  simp only [oddEncode, oddDecode, LinearMap.comp_apply, insert_forget h, p.recover, ret]

end Trial
end NR15.Tier
