import LDMI.Reindex
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The public specification uses the mathlib determinant, on the subtype
of the chosen indices. -/
open Finset
namespace LDMI
variable {V K : Type*} [DecidableEq V] [Fintype V] [Field K]

def principal (A : Mat V K) (s : Finset V) : Matrix s s K :=
  Matrix.of fun i j => A i.val j.val

theorem reg_det (A : Mat V K) (s : Finset V) :
    Reg A s ↔ (principal A s).det ≠ 0 := by
  let B : Mat s K := fun i j => A i.val j.val
  have h : Reg A s ↔ Reg B univ := by
    have e : (univ : Finset s).image Subtype.val = s := by ext; simp
    simpa only [e] using (reg_image (B := A) (A := B) (s := univ)
      (j := Subtype.val) Subtype.val_injective (fun _ _ _ _ => rfl))
  rw [h, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit]
  have he : ∀ v, (principal A s).mulVec v = mv B v := fun _ => rfl
  constructor
  · intro hr v w eq
    have ez : (principal A s).mulVec (v - w) = 0 := by
      rw [Matrix.mulVec_sub,eq,sub_self]
    rw [he] at ez
    have hz : Null B univ (v - w) := ⟨by simp [Supp], fun i _ => congrFun ez i⟩
    exact sub_eq_zero.mp (funext (hr _ hz))
  · intro hin v hv
    have e : (principal A s).mulVec v = (principal A s).mulVec 0 := by
      rw [Matrix.mulVec_zero,he]
      exact funext fun i => hv.2 i (mem_univ _)
    exact fun i => congrFun (hin e) i

end LDMI
