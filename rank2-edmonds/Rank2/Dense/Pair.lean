import Rank2.Dense.Entries
import Rank2.Large.Interface

/-! Two charged scans and explicit output of the two factor panels.
Only the two selected addresses are passed through the continuations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Dense
open Matrix Run Code
variable {n p m w b : ℕ} {K : Type} [Field K]

open Forest Large
variable [DecidableEq K] {g : Gauge K} {A : Block n p K}

abbrev Panels (n p : ℕ) := Both (Rect n 2) (Rect 2 p)

def writeU (d e : Corner n p) (i : Fin n) (t : Fin 2) : Code (Rect n p) Scalar :=
  if t = 0 then left (initial n p) d i else left (reduced d) e i

def writeV (d e : Corner n p) (t : Fin 2) (j : Fin p) : Code (Rect n p) Scalar :=
  if t = 0 then right (initial n p) d j else right (reduced d) e j

def emit (d e : Corner n p) : Code (Rect n p) (Panels n p) :=
  .pair (matrix (writeU d e)) (matrix (writeV d e))

def splitBlock (n p : ℕ) : Code (Rect n p) (Panels n p) :=
  find (initial n p) fun d => find (reduced d) (emit d)

def blockW (n p : ℕ) :=
  n*p*6 + (n*p*23 + (matCost n 2 44 + matCost 2 p 44))

def ceiling (b : ℕ) := 8*b+36

theorem writeU_ok (hA : Small g b A) (d e : Corner n p) (i : Fin n) (t : Fin 2) :
    Gives g (writeU d e i t) A (U A d e i t) 44 (ceiling b) := by
  unfold writeU U ceiling
  rw [Matrix.of_apply]
  split
  · exact ((basic hA).left_ok d i).weaken (by decide) (by omega)
  · exact ((second hA d).left_ok e i).weaken (by decide) (by omega)

theorem writeV_ok (hA : Small g b A) (d e : Corner n p) (t : Fin 2) (j : Fin p) :
    Gives g (writeV d e t j) A (V A d e t j) 44 (ceiling b) := by
  unfold writeV V ceiling
  rw [Matrix.of_apply]
  split
  · exact ((basic hA).right_ok d j).weaken (by decide) (by omega)
  · exact ((second hA d).right_ok e j).weaken (by decide) (by omega)

theorem emit_ok (hA : Small g b A) (d e : Corner n p) :
    Meets ((emit d e).run (height g) A) (U A d e,V A d e)
      (matCost n 2 44 + matCost 2 p 44) (ceiling b) := by
  have hu := matrix_meets (M := U A d e) (f := writeU d e)
    (fun i t => (writeU_ok hA d e i t).meets)
  have hv := matrix_meets (M := V A d e) (f := writeV d e)
    (fun t j => (writeV_ok hA d e t j).meets)
  simpa only [emit,Fintype.card_fin,max_self] using pair_meets hu hv

/-- Factor certificate and output bit bound, on the actual two matrices. -/
structure Pieces (g : Gauge K) (h : ℕ) (A : Block n p K) (z : Panels n p K) : Prop where
  product : Matrix.of z.1 * Matrix.of z.2 = A
  lowU : Small g h (Matrix.of z.1)
  lowV : Small g h (Matrix.of z.2)

theorem splitBlock_ok (hA : Small g b A) (hr : A.rank ≤ 2) :
    ∃ z : Panels n p K, Meets ((splitBlock n p).run (height g) A) z (blockW n p) (ceiling b) ∧
      Pieces g (ceiling b) A z := by
  obtain ⟨d,hd,h₁⟩ := (basic hA).find_ok
  obtain ⟨e,he,h₂⟩ := (second hA d).find_ok
  refine ⟨(U A d e,V A d e),?_,factors hr hd he,
    fun i t => (writeU_ok hA d e i t).small,fun t j => (writeV_ok hA d e t j).small⟩
  exact (h₁ (fun d => find (reduced d) (emit d))
    (h₂ (emit d) (emit_ok hA d e))).weaken le_rfl (by unfold ceiling; omega)

theorem blockW_bound (hn : 0 < n) (hp : 0 < p) : blockW n p + 4 ≤ 227 * (n*p) := by
  have h₁ := Nat.le_mul_of_pos_right n hp
  have h₂ := Nat.le_mul_of_pos_left p hn
  unfold blockW matCost
  omega

end Rank2.Audit.Dense
