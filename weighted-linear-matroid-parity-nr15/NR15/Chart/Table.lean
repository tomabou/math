import NR15.Chart.Quotient
import NR15.Trace.Read

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chart
open NR53 Matrix Finset Skew NR53.Branched
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p h n m : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {B C : Matrix (Fin n) (Fin n) F} {D : Matrix (Fin m) (Fin m) F}

open NR53.Phys NR53.Phys.Table
variable {I : Type} [Fintype I] {Z : Table F p h I}
  {g : ↥J × Bool ≃ Fin r} {w : Fin p → ℤ} {G : Trail I} {H : Form F p}
  {z : I → F} {x y : Axis p → F}

def target (g : ↥J × Bool ≃ Fin r) (h : ℕ) (y : Axis p → F) : Fin (r+h+h) → F :=
  fun i => match (arrange g h).symm i with
  | .inl (j,b) => y (j.val,b)
  | .inr _ => 0

theorem target_real (y : Axis p → F) (j : ↥J) (b : Bool) :
    target g h y (arrange g h (.inl (j,b))) = y (j.val,b) := by
  simp [target]

theorem basic (g : ↥J × Bool ≃ Fin r) (h : ℕ) (y : Axis p → F) :
    (∑ j : Axis p, if a : j.1 ∈ J then y j •
      Pi.basisFun F (Fin (r+h+h)) (arrange g h (.inl (⟨j.1,a⟩,j.2))) else 0) =
      target g h y := by
  ext i
  rw [Finset.sum_apply]
  obtain ⟨i,rfl⟩ := (arrange g h).surjective i
  rcases i with ⟨⟨j,a⟩,b⟩|e
  · rw [target_real,sum_eq_single (j,b)]
    · simp [a]
    · rintro ⟨k,c⟩ _ u
      split
      next v =>
        have n : (⟨j,a⟩,b) ≠ ((⟨k,v⟩:↥J),c) := by
          intro t
          exact u (congrArg (fun p : ↥J × Bool => (p.1.val,p.2)) t.symm)
        simp [n]
      rfl
    simp
  rw [sum_eq_zero]
  · simp [target]
  intro j _
  split <;> simp

theorem black_row (t : Z.Interior G A J w) (i : Fin (r+h+h)) (u : i.val < r+h) :
    Z.side (Z.atRow g i) = 1 := by
  obtain ⟨i,rfl⟩ := (arrange g h).surjective i
  rw [row_at]
  rcases i with ⟨j,b⟩|⟨e,(_|_)⟩
  · exact (t.fits.realSide _).trans (ite_eq_left j.property)
  · exact t.row _
  change (Fin.natAdd (r+h) e).val < _ at u
  simp at u

theorem black_zero (t : Z.Interior G A J w) (k : I) (e : Z.side k = 1) :
    Z.vector g k = 0 := by
  ext i
  rw [Table.vector]
  split
  next u =>
    by_contra z
    have f := (t.fits.legal _ _ z).1
    rw [black_row t i u,e] at f
    omega
  rfl

theorem formula (t : Z.Interior G A J w) (x y : Axis p → F) :
    inside (Z.matrix g) (coeff J x y) =
      target g h y - ∑ i, x i • Z.vector g (Z.names.first i) := by
  rw [inside,← basic,← sum_sub_distrib]
  apply sum_congr rfl
  rintro ⟨j,b⟩ _
  simp only [up,coeff]
  by_cases m : j ∈ J
  · rw [basis_col (i:=⟨j,m⟩),ite_eq_left m,dite_eq_left m,black_zero t _
      ((t.fits.realSide (j,b)).trans (ite_eq_left m)),smul_zero,sub_zero]
  rw [empty_col j m,ite_eq_right m,dite_eq_right m,neg_smul,zero_sub]

end NR15.Chart
