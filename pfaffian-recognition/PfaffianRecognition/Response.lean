import PfaffianRecognition.Update

/-!
# One response for all orientation tests

The translated weighted inverse columns are affine in the single response
matrix. The normalized square root therefore fits degree two, regardless
of the number of crossings. The objective is only used in the proof.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian
open BoundedRank BoundedRank.Algorithm

variable {n m : ℕ} {F : Type} [Field F] {G : Graph n m} {a y : Point m F}

/-- The array passed to the common-center construction. -/
def core (G : Graph n m) (a : Point m F) : Data 2 m F :=
  (project (blocks G) (tutte G a)).2

lemma core_eq (r : (tutte G a).det ≠ 0) :
    square (core G a) = -((blocks (F := F) G).2 * ((tutte G a)⁻¹ * (blocks (F := F) G).1)) := by
  simp only [core,project,pivot,square_flatMat,LA.solve_inv 0 r]

lemma det_translate (h : Simple G) (r : (tutte G a).det ≠ 0) (y : Point m F) :
    (tutte G (a+y)).det = (tutte G a).det * (gate (core G a) y).det := by
  rw [tutte_add,← blocks_mul h y,Matrix.mul_assoc,det_update r]
  simp only [gate,core_eq r,Matrix.mul_neg,sub_neg_eq_add,Matrix.mul_assoc]

theorem reg_iff (h : Simple G) (r : (tutte G a).det ≠ 0) :
    Reg (core G a) y ↔ (tutte G (a+y)).det ≠ 0 := by
  rw [det_translate h r]
  simp [Reg,r]

def lifted (G : Graph n m) (a : Point m F) (M : Block 2 m F) :
    Matrix (Fin n) (Row 2 m) F :=
  ((tutte G a)⁻¹ * (blocks (F := F) G).1) *
    (drive 2 a + M * (1 + square (core G a) * drive 2 a))

lemma gate_lift {D : Data 2 m F} (a : Point m F) (s : Reg D y) :
    gate D y * (drive 2 a + resp D y * (1 + square D * drive 2 a)) = drive 2 (a+y) := by
  rw [Matrix.mul_add,← Matrix.mul_assoc,s.equation,Matrix.mul_add,Matrix.mul_one,
    drive_add,gate,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
  exact sub_add_add_cancel _ _ _

/-- Multiply by the translated pencil to avoid divisions by individual edge weights. -/
theorem lifted_response (h : Simple G) (r : (tutte G a).det ≠ 0)
    (s : Reg (core G a) y) :
    lifted G a (resp (core G a) y) =
      (tutte G (a+y))⁻¹ * (blocks (F := F) G).1 * drive 2 (a+y) := by
  have t : tutte G (a+y) * ((tutte G a)⁻¹ * (blocks (F := F) G).1) =
      (blocks (F := F) G).1 * gate (core G a) y := by
    rw [tutte_add,← blocks_mul h y,Matrix.add_mul,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr r),Matrix.one_mul,gate,core_eq r,
      Matrix.mul_neg,sub_neg_eq_add,Matrix.mul_add,Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have b : tutte G (a+y) * lifted G a (resp (core G a) y) =
      (blocks (F := F) G).1 * drive 2 (a+y) := by
    rw [lifted,← Matrix.mul_assoc,t,Matrix.mul_assoc,gate_lift a s]
  rw [Matrix.mul_assoc,← b,Matrix.nonsing_inv_mul_cancel_left _ _
    (isUnit_iff_ne_zero.mpr ((reg_iff h r).mp s))]

lemma lifted_entry (h : Simple G) (r : (tutte G a).det ≠ 0)
    (s : Reg (core G a) y) (i : Fin n) (e : Fin m) (j : Fin 2) :
    lifted G a (resp (core G a) y) i (e,j) =
      (a+y) e * (tutte G (a+y))⁻¹ i (head G e j) := by
  rw [lifted_response h r s,drive,Matrix.mul_diagonal]
  simp only [blocks,mul_cols,mul_comm]

lemma fits_lifted (G : Graph n m) (a : Point m F) (i : Fin n) (j : Row 2 m) :
    Fits 1 (fun M => lifted G a M i j) := by
  let U := (tutte G a)⁻¹ * (blocks (F := F) G).1
  let W := 1 + square (core G a) * drive 2 a
  have q (M : Block 2 m F) : lifted G a M i j =
      ∑ k, U i k * (drive 2 a k j + ∑ l, M k l * W l j) := by
    unfold lifted
    rw [Matrix.mul_apply]
    simp only [Matrix.add_apply,Matrix.mul_apply,W,U]
  simp only [q]
  apply Fits.sum
  intro k _
  apply Fits.scale
  apply Fits.add (Fits.scalar _ _)
  apply Fits.sum
  exact fun l _ => (Fits.entry k l).rscale _

def objective (G : Graph n m) (a : Point m F) (u : Bits m) (M : Block 2 m F) : F :=
  let L := lifted G a M
  let b := fun e => L (G e).2 (e,0)
  form G u 1 b (fun e f => b e * b f +
    (L (G f).1 (e,1) * L (G e).1 (f,1) + L (G f).2 (e,1) * L (G e).1 (f,0)))

/-- The degree bound is independent of the graph and all bits of the query. -/
theorem fits_objective (G : Graph n m) (a : Point m F) (u : Bits m) :
    Fits 2 (objective G a u) := by
  have q := fits_lifted G a
  unfold objective form
  apply Fits.add
  · by_cases c : u none = true
    · simp only [if_pos c]
      apply Fits.sum
      intro e _
      apply Fits.sum
      intro f _
      by_cases d : Cross G e f
      · simp only [if_pos d]
        exact ((q _ _).mul (q _ _)).add (((q _ _).mul (q _ _)).add ((q _ _).mul (q _ _)))
      · simp only [if_neg d]
        exact Fits.scalar _ _
    · simp only [if_neg c]
      exact Fits.scalar _ _
  · apply Fits.add (Fits.scalar _ _)
    apply Fits.sum
    intro e _
    by_cases d : orient u e = true
    · simp only [if_pos d]
      exact (q _ _).up (by decide)
    · simp only [if_neg d]
      exact Fits.scalar _ _

variable [CharP F 2]

theorem bad_response (h : Simple G) (r : (tutte G a).det ≠ 0)
    (s : Reg (core G a) y) (u : Bits m) :
    bad G u (a+y) = (tutte G (a+y)).det * (objective G a u (resp (core G a) y))^2 := by
  rw [bad_formula h ((reg_iff h r).mp s)]
  simp only [objective,lifted_entry h r s,pairTerm,singleTerm]
  rfl

lemma hit_iff (h : Simple G) (r : (tutte G a).det ≠ 0) (s : Reg (core G a) y) (u : Bits m) :
    Hit (core G a) (objective G a u) y ↔ bad G u (a+y) ≠ 0 := by
  rw [bad_response h r s]
  simp [Hit,s,(reg_iff h r).mp s]

end Pfaffian
