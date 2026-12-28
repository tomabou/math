import Main
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Worked examples for Sections 6–7 of the paper

The proofs below use the definitions in Main and are checked by
`bash scripts/verify.sh`. The main theorem has no dependency on these examples.
The labels 1, 2 and 3 of the paper are 0, 1 and 2 in Lean.

The variable t at entry (3,1) of the example distinguishes the two centers.
For t = 1 the two end labels are both necessary on the restricted array.
On the full array the middle label can be omitted.
-/

set_option autoImplicit false
noncomputable section

namespace ReadingExamples
open BoundedRank
open Matrix

variable {F : Type} [Field F]

/-- Identify labels with the rows for block size one. -/
def row (n : ℕ) : Fin n ≃ Row 1 n where
  toFun i := (i, 0)
  invFun i := i.1
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)

/-- The entry t in position (3,1) is 0 at the origin and 1 after the move. -/
def chain (t : F) : Data 1 3 F :=
  fun p => !![0, 0, 0; -1, 0, 0; t, -1, 0] p.1.1 p.2.1

def response3 (t : F) (x : Point 3 F) : Block 1 3 F :=
  Matrix.of fun i j =>
    !![x 0, 0, 0;
       -(x 0 * x 1), x 1, 0;
       t * x 0 * x 2 + x 0 * x 1 * x 2, -(x 1 * x 2), x 2] i.1 j.1

/-- The gate determinant is one, before and after moving the center. -/
theorem det_chain (t : F) (x : Point 3 F) : (gate (chain t) x).det = 1 := by
  rw [← Matrix.det_submatrix_equiv_self (row 3), Matrix.det_fin_three]
  simp [gate, drive, Matrix.diagonal_mul, square, chain, row]

theorem chain_reg (t : F) (x : Point 3 F) : Reg (chain t) x := by
  rw [Reg, det_chain]
  exact one_ne_zero

/-- A single identity gives both response matrices used in Section 7.1. -/
theorem chain_resp (t : F) (x : Point 3 F) : resp (chain t) x = response3 t x := by
  apply (chain_reg t x).unique
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a
  fin_cases b
  fin_cases i <;> fin_cases j <;>
    simp [gate, drive, Matrix.mul_apply, square, chain,
      response3, Fintype.sum_prod_type, Fin.sum_univ_succ, Matrix.one_apply,
      Matrix.diagonal_apply] <;> ring

/-- The sole varying entry in the changed array is t + x₂. -/
theorem chain_change (t : F) (x : Point 3 F) :
    BoundedRank.change (chain t) x = chain (t + x 1) := by
  unfold BoundedRank.change
  rw [chain_resp]
  funext p
  rcases p with ⟨⟨i,a⟩,⟨j,b⟩⟩
  fin_cases i <;> fin_cases j <;>
    simp [flatMat, square, chain, response3, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_succ]

/-- The original objective is the determinant of the motivating pencil. -/
theorem objective_det (x : Point 3 F) :
    resp (chain 0) x (2,0) (0,0) =
      (!![x 0, 1, 0; 0, x 1, 1; 0, 0, x 2] : Matrix (Fin 3) (Fin 3) F).det := by
  rw [chain_resp, Matrix.det_fin_three]
  simp [response3]

theorem two_steps (u v : F) :
    BoundedRank.change (chain 0) ![(0 : F), 1, 0] = chain 1 ∧
    resp (chain 0) ![u, 1, v] (2,0) (0,0) = u * v := by
  rw [chain_change, chain_resp]
  simp [response3]


/-! ## Section 6. The two endpoints and the effect of an outside move. -/

/-- The increasing tuple (1,3) in one-based notation. -/
def ends : Inc 2 3 :=
  OrderEmbedding.ofStrictMono ![0, 2] (by
    intro i j
    fin_cases i <;> fin_cases j <;> decide)

def pairData (t : F) : Data 1 2 F :=
  fun p => !![0, 0; t, 0] p.1.1 p.2.1

theorem pull_chain (t : F) : pull (chain t) ends = pairData t := by
  funext p
  rcases p with ⟨⟨i,a⟩,⟨j,b⟩⟩
  fin_cases i <;> fin_cases j <;> rfl

def response2 (t : F) (x : Point 2 F) : Block 1 2 F :=
  Matrix.of fun i j => !![x 0, 0; t * x 0 * x 1, x 1] i.1 j.1

theorem pair_reg (t : F) (x : Point 2 F) : Reg (pairData t) x := by
  rw [Reg, ← Matrix.det_submatrix_equiv_self (row 2), Matrix.det_fin_two]
  simp [gate, drive, Matrix.diagonal_mul, square, pairData, row]

theorem pair_resp (t : F) (x : Point 2 F) : resp (pairData t) x = response2 t x := by
  apply (pair_reg t x).unique
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a
  fin_cases b
  fin_cases i <;> fin_cases j <;>
    simp [gate, drive, Matrix.mul_apply, square, pairData, response2,
      Fintype.sum_prod_type, Fin.sum_univ_succ, Matrix.one_apply,
      Matrix.diagonal_apply]
  ring

/-- At degree one the objectives of the formalization are affine. -/
theorem affine {n d : ℕ} {f : Block d n F → F} (hf : Fits 1 f)
    (A B : Block d n F) : f (A + B) + f 0 = f A + f B := by
  obtain ⟨L, h⟩ := hf
  simp only [h, ← map_add]
  apply congrArg L
  funext p
  simp only [Pi.add_apply, tensor, Fin.prod_univ_one]
  cases p 0 <;> simp [slot]

/-- The manuscript's local assertion ℒ₁ on two scalar labels. -/
def canOmit (E : Data 1 2 F) : Prop :=
  ∀ f : Block 1 2 F → F, Fits 1 f → (∃ x, Hit E f x) →
    ∃ y, Hit E f y ∧ (y 0 = 0 ∨ y 1 = 0)

/-- Before the outside move the affine identity reduces every witness to an axis. -/
theorem before : canOmit (pairData (0 : F)) := by
  rintro f hf ⟨x, _, hx⟩
  by_contra h
  have van (y : Point 2 F) (axis : y 0 = 0 ∨ y 1 = 0) :
      f (resp (pairData 0) y) = 0 := by
    by_contra hn
    exact h ⟨y, ⟨pair_reg _ _, hn⟩, axis⟩
  let u : Point 2 F := ![x 0, 0]
  let v : Point 2 F := ![0, x 1]
  have split : resp (pairData 0) x = resp (pairData 0) u + resp (pairData 0) v := by
    rw [pair_resp, pair_resp, pair_resp]
    ext ⟨i,a⟩ ⟨j,b⟩
    fin_cases i <;> fin_cases j <;> simp [u,v,response2]
  have zero : f 0 = 0 := by simpa using van 0 (Or.inl rfl)
  have hsum := affine hf (resp (pairData 0) u) (resp (pairData 0) v)
  rw [← split, zero, van u (Or.inr rfl), van v (Or.inl rfl), add_zero, add_zero] at hsum
  exact hx hsum

/-- The new lower-left response entry is uv and vanishes on both axes. -/
theorem after : ¬canOmit (pairData (1 : F)) := by
  intro h
  have witness : Hit (pairData 1) (fun M => M (1,0) (0,0)) ![(1 : F),1] := by
    refine ⟨pair_reg _ _, ?_⟩
    rw [pair_resp]
    simp [response2]
  obtain ⟨y, ⟨_,hy⟩, haxis⟩ := h _ (Fits.entry _ _) ⟨_,witness⟩
  rw [pair_resp] at hy
  rcases haxis with h0 | h1
  · simp [response2, h0] at hy
  · simp [response2, h1] at hy

/-- The test b(T) = T₂₁ read on the pair (1,3) after a move x. -/
def entryTest : Poly 1 2 := MvPolynomial.X ((1,0),(0,0))

theorem observe (x : Point 3 F) :
    onData (pull (BoundedRank.change (chain 0) x) ends) entryTest = x 1 := by
  rw [chain_change, pull_chain, entryTest, onData_X]
  simp [pairData]


/-! ## Section 7.1. After the move every degree-one witness can lose a label. -/

def canOmit3 (E : Data 1 3 F) : Prop :=
  ∀ f : Block 1 3 F → F, Fits 1 f → (∃ x, Hit E f x) →
    ∃ y, Hit E f y ∧ ∃ i, y i = 0

theorem all_three_required : ¬canOmit3 (chain (0 : F)) := by
  intro h
  have w : Hit (chain 0) (fun M => M (2,0) (0,0)) ![(1 : F),1,1] := by
    refine ⟨chain_reg _ _, ?_⟩
    rw [chain_resp]
    simp [response3]
  obtain ⟨y, ⟨_, hy⟩, i, hi⟩ := h _ (Fits.entry _ _) ⟨_,w⟩
  rw [chain_resp] at hy
  simp [response3] at hy
  fin_cases i
  · exact hy.1.1 hi
  · exact hy.1.2 hi
  · exact hy.2 hi

/-- The full response is an affine combination of responses on the coordinate
planes. The last four terms isolate the (3,1) direction on the plane x₂=0. -/
theorem planes_identity (u v w : F) :
    let R := fun a b c => resp (chain (1 : F)) ![a,b,c]
    R u v w = R u v 0 + R 0 v w - R 0 v 0 +
      (1 + v) • (R u 0 w - R u 0 0 - R 0 0 w + R 0 0 0) := by
  dsimp only
  simp only [chain_resp]
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> simp [response3]
  ring

theorem after_move : canOmit3 (chain (1 : F)) := by
  rintro f ⟨L, hf⟩ ⟨x, _, hx⟩
  by_contra h
  let V := fun a b c => tensor 1 (resp (chain (1 : F)) ![a,b,c])
  have van (a b c : F) (p : a = 0 ∨ b = 0 ∨ c = 0) : L (V a b c) = 0 := by
    change L (tensor 1 (resp (chain 1) ![a,b,c])) = 0
    rw [← hf]
    by_contra hn
    apply h
    refine ⟨![a,b,c], ⟨chain_reg _ _,hn⟩,?_⟩
    rcases p with h₁ | h₂ | h₃
    · exact ⟨0,h₁⟩
    · exact ⟨1,h₂⟩
    · exact ⟨2,h₃⟩
  let u := x 0
  let v := x 1
  let w := x 2
  have planes : V u v w = V u v 0 + V 0 v w - V 0 v 0 +
      (1+v) • (V u 0 w - V u 0 0 - V 0 0 w + V 0 0 0) := by
    funext p
    simp only [V, tensor, Fin.prod_univ_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    cases p 0 with
    | none => simp [slot]
    | some ij =>
      simpa only [slot, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] using
        congrArg (fun M : Block 1 3 F => M ij.1 ij.2)
        (planes_identity u v w)
  have eq : x = ![u,v,w] := by
    funext i
    fin_cases i <;> rfl
  apply hx
  rw [hf,eq]
  change L (V u v w) = 0
  rw [planes]
  simp only [map_add, map_sub, map_smul, van u v 0 (by simp), van 0 v w (by simp),
    van 0 v 0 (by simp), van u 0 w (by simp), van u 0 0 (by simp), van 0 0 w (by simp),
    van 0 0 0 (by simp), add_zero, sub_zero, smul_zero]


/-! ## Section 7.2. An unused label still needs an image. -/

abbrev leftPos : OI.Pivot 1 1 := ⟨3, fun _ => some ((2,0),(0,0))⟩
abbrev rightPos : OI.Pivot 1 1 := ⟨5, fun _ => some ((4,0),(1,0))⟩
abbrev noGap : OI.Pivot 1 1 := ⟨3, fun _ => some ((2,0),(1,0))⟩

theorem pivot_match : leftPos.Embeds rightPos := by
  refine ⟨![1,2,4], ?_, fun _ => rfl⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem pivot_gap : ¬leftPos.Embeds noGap := by
  rintro ⟨f,hf,h⟩
  have a : f 2 = 2 ∧ f 0 = 1 := by
    simpa [leftPos, noGap, OI.move] using (h 0)
  have h₁ := hf (show (0 : Fin 3) < 1 by decide)
  have h₂ := hf (show (1 : Fin 3) < 2 by decide)
  rw [a.2] at h₁
  rw [a.1] at h₂
  exact (show ∀ k : Fin 3, ¬(1 < k ∧ k < 2) by decide) (f 1) ⟨h₁,h₂⟩

/-! ## Sections 7.4–7.5. Records, divisibility and cancellation. -/

/-- The two components are the exponents in (1,j) and (j,1). -/
def exps (a b : ℕ) (i : Bool × Fin 1 × Fin 1) : ℕ := if i.1 then b else a

abbrev lead3 : OI.Star 1 :=
  ⟨2, fun _ => 1, ![exps 1 0, exps 0 2]⟩
abbrev lead4 : OI.Star 1 :=
  ⟨3, fun _ => 1, ![exps 0 0, exps 1 0, exps 0 2]⟩

theorem record_match : lead3.Divides lead4 := by
  refine ⟨le_rfl, ![1,2], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> exact le_rfl

/-- Eliminate the two leading powers using the previous equation ay − 1. -/
theorem two_cancellations {R : Type} [CommRing R] (a y : R) :
    a * (y^2 - 1) - y * (a*y - 1) = y - a ∧
    a * (y - a) - (a*y - 1) = 1 - a^2 := by
  constructor <;> ring

/-- Both points satisfy the old equation and its guard. The new tests distinguish them. -/
theorem two_points :
    let valid := fun a y : ℚ => a*y - 1 = 0 ∧ a ≠ 0
    let original := fun y : ℚ => y^2 - 1
    let finalTest := fun a : ℚ => 1 - a^2
    valid 1 1 ∧ valid 2 (1/2) ∧ original 1 = 0 ∧ original (1/2) ≠ 0 ∧
      finalTest 1 = 0 ∧ finalTest 2 ≠ 0 := by
  norm_num

abbrev oldLead : OI.Star 1 := ⟨1, fun _ => 1, fun _ => exps 0 0⟩
abbrev freshLead : OI.Star 1 := ⟨0, fun _ => 2, Fin.elim0⟩

/-- An old rule with two labels cannot divide the new one-label record. -/
theorem one_label_fresh : ¬oldLead.Divides freshLead := by
  rintro ⟨_,f,_,_⟩
  exact Fin.elim0 (f 0)

end ReadingExamples
