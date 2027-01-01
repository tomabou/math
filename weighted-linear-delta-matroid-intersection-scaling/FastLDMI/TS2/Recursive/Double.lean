import FastLDMI.TS2.Recursive.Trace

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Recursive

open Tier.Panel Numeric.Entry Numeric.Entry.Code
variable {i : ℕ} {K : Type} [Field K] {B G Q : PairTable i K}
    {A : ChartMat i K} {y : Face i K} {p q : Labels i}
    {T U : Type} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

theorem twin (p q : Labels i) : index q = index p ↔ q = p ∨ q = p.swap := by
  rcases p with _|_ <;> rcases q with _|_ <;> simp [index,Sum.swap]

theorem asym (p : Labels i) : p ≠ p.swap := by cases p <;> simp [Sum.swap]

def project (p : Labels i) (b : Fin 2) : Labels i := if b = 0 then p else p.swap

theorem project_span (p : Labels i) : Span (fun j => index j = index p) (project p) := by
  refine ⟨?_,?_,?_⟩
  · intro a b e
    unfold project at e
    split_ifs at e <;> first | omega | exact (asym p e).elim | exact (asym p e.symm).elim
  · intro j; simp only [project,twin];split <;> tauto
  intro q n
  rcases (twin p q).mp n with rfl|rfl
  · exact ⟨0,rfl⟩
  exact ⟨1,rfl⟩

theorem square_nz (w : Localized G) (p : Labels i) :
    G p p * G p.swap p.swap - G p p.swap * G p.swap p ≠ 0 := by
  have a := ((w.border (index p)).unit (project_span p) w.unit).ne_zero
  rw [det_fin_two] at a
  exact a

theorem two (w : Localized G) (p q : Labels i) (B : PairTable i K) :
    G p p * B p q + G p.swap p * B p.swap q = (Gᵀ * B) p q := by
  rw [mul_apply,←sum_pair (f:=fun j => G j p * B j q) (asym p)]
  apply sum_subset (subset_univ _)
  intro j _ j'
  have h : index j ≠ index p := fun x => j' (by simpa using (twin p j).mp x)
  rw [w.diagonal _ _ h,zero_mul]

theorem formula (w : Localized G) (p q : Labels i) (B : PairTable i K) :
    (G p.swap p.swap * B p q - G p.swap p * B p.swap q) /
      (G p p * G p.swap p.swap - G p p.swap * G p.swap p) = ((G⁻¹)ᵀ * B) p q := by
  let X := (G⁻¹)ᵀ * B
  have h : Gᵀ * X = B := by
    rw [← Matrix.mul_assoc,←transpose_mul,nonsing_inv_mul _ w.unit,transpose_one,one_mul]
  have y := two w p q X
  have j := two w p.swap q X
  rw [h] at y j
  rw [Sum.swap_swap] at j
  change _ / _ = X p q
  rw [div_eq_iff (square_nz w p),← y,← j]
  ring

end Recursive

end
end FastLDMI.TS2
