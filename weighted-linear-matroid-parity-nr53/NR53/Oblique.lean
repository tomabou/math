import NR53.CrossCode

/-! P.1.2. Required columns are indexed by their private axes.
The equality table tests a scalar price sum only. The metric constraint
forces co-location whenever that test succeeds on a nonzero. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Prices
open Matrix Finset

section
variable {F : Type} [Field F] {r e : ℕ} {D : Prices r e}
  {K E B R : Matrix (Fin r) (Fin r) F} {x y z : Fin r}

def located (D : Prices r e) (K : Matrix (Fin r) (Fin r) F) :=
  ∀ z, D.supports z (K.col z)

def face (D : Prices r e) (K : Matrix (Fin r) (Fin r) F) :=
  Matrix.of fun x z => if D.price x + D.price z = 0 then K x z else 0

theorem zero_dist_same (eq : D.dist x y = 0) : D.same x y := by
  intro i hi
  by_contra sep
  rw [edge] at eq
  have t : (if (x ∈ D.side i ↔ y ∈ D.side i) then 0 else (D.len i:ℤ)) ≤
      ∑ j, if (x ∈ D.side j ↔ y ∈ D.side j) then 0 else (D.len j:ℤ) :=
    single_le_sum (f := fun j => if (x ∈ D.side j ↔ y ∈ D.side j) then 0 else (D.len j:ℤ))
      (fun j _ => by split <;> omega) (mem_univ i)
  rw [ite_eq_right sep,eq] at t
  omega

theorem dist_eq (h : D.dist x y = 0) : D.dist x = D.dist y := by
  funext z
  have a := D.dist_triangle x y z
  have b := D.dist_triangle y x z
  rw [D.dist_comm y x] at b
  omega

theorem located.equal (h : D.located K) (nz : D.face K x z ≠ 0) :
    D.price x = -D.price z ∧ D.dist x = D.dist z ∧ K x z ≠ 0 := by
  simp only [face,of_apply] at nz
  split at nz
  · have a := h z x nz
    have b : 0 ≤ D.dist x z := D.nonneg _ _
    exact ⟨by omega,dist_eq (by omega),nz⟩
  · contradiction

theorem located.reverse (h : D.located K) (b : CrossInverse (D.face K) B)
    (nz : B z x ≠ 0) : D.price x = -D.price z ∧ D.dist x = D.dist z := by
  have t := b.label (fun i => (D.price i,D.dist i)) (fun j => (-D.price j,D.dist j))
    (fun i j m => Prod.ext (h.equal m).1 (h.equal m).2.1) z x nz
  exact Prod.mk.inj t.symm

theorem located.link (h : D.located K) (b : CrossInverse (D.face K) B)
    (a : K y z ≠ 0) (c : B z x ≠ 0) : D.before y x := by
  obtain ⟨eq,d⟩ := h.reverse b c
  have v := h z y a
  rw [before,D.dist_comm y x,d,D.dist_comm z y]
  omega

theorem located.tri (h : D.located K) (b : CrossInverse (D.face K) B) : D.Tri (K * B) := by
  intro x y nz
  rw [Matrix.mul_apply] at nz
  obtain ⟨k,_,t⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact h.link b (mul_ne_zero_iff.mp t).1 (mul_ne_zero_iff.mp t).2

theorem located.diag (h : D.located K) (b : CrossInverse (D.face K) B) :
    D.diagPart (K * B) = D.face K * B := by
  ext x y
  simp only [diagPart,face,of_apply,Matrix.mul_apply,branch_sum]
  apply sum_congr rfl
  intro i _
  by_cases c : B i y = 0
  · simp [c]
  have := (h.reverse b c).1
  split_ifs <;> first | omega | simp

theorem located.project (h : D.located K) (t : D.Tri R) :
    D.face (R*K) = D.diagPart R * D.face K := by
  ext i j
  have e := (h j).filter t
  exact congrFun e i

end

/-! P.1.3 as a full-size projection. Place the two-sided generalized
inverse B on the equality matrix E. The lift I + KB − EB has diagonal
blocks I. Restoration by its inverse, followed by I − EB, carries out
the simultaneous elimination without pairing pivot rows with columns. -/
section
variable {F : Type} [Field F] {r e : ℕ} {D : Prices r e}
  {K E B R M : Matrix (Fin r) (Fin r) F}

theorem tri_one (D : Prices r e) : D.Tri (1 : Matrix (Fin r) (Fin r) F) := by
  intro x y nz
  by_cases h : x = y
  · rw [h]; exact D.self _
  · simp [h] at nz

theorem Tri.mask (a : D.Tri M) : D.Tri (D.diagPart M) := by
  intro x y nz
  apply a
  intro t
  simp [diagPart,t] at nz

theorem Tri.add (a : D.Tri M) (b : D.Tri R) : D.Tri (M+R) := by
  intro x y nz
  by_cases h : M x y = 0
  · exact b _ _ (by simpa [h] using nz)
  · exact a _ _ h

theorem Tri.sub (a : D.Tri M) (b : D.Tri R) : D.Tri (M-R) := by
  intro x y nz
  by_cases h : M x y = 0
  · exact b _ _ (by simpa [h] using nz)
  · exact a _ _ h

theorem Tri.mul (a : D.Tri M) (b : D.Tri R) : D.Tri (M*R) := by
  intro x y nz
  rw [Matrix.mul_apply] at nz
  obtain ⟨z,_,n⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact (a _ _ (mul_ne_zero_iff.mp n).1).trans (b _ _ (mul_ne_zero_iff.mp n).2)

@[simp] theorem mask_one (D : Prices r e) :
    D.diagPart (1 : Matrix (Fin r) (Fin r) F) = 1 := by
  ext i j
  by_cases z : i = j <;> simp [diagPart,Matrix.one_apply,z]

@[simp] theorem mask_add (D : Prices r e) (R M : Matrix (Fin r) (Fin r) F) :
    D.diagPart (R+M) = D.diagPart R + D.diagPart M := by
  ext i j
  simp only [diagPart,of_apply,Matrix.add_apply]
  split_ifs <;> simp

@[simp] theorem mask_sub (D : Prices r e) (R M : Matrix (Fin r) (Fin r) F) :
    D.diagPart (R-M) = D.diagPart R - D.diagPart M := by
  ext i j
  simp only [diagPart,of_apply,Matrix.sub_apply]
  split_ifs <;> simp

@[simp] theorem mask_mask (D : Prices r e) (R : Matrix (Fin r) (Fin r) F) :
    D.diagPart (D.diagPart R) = D.diagPart R := by
  ext i j
  by_cases h : D.price i = D.price j <;> simp [diagPart,h]

def lift (D : Prices r e) (K B : Matrix (Fin r) (Fin r) F) :=
  1 + K*B - D.face K * B

def project (D : Prices r e) (K B : Matrix (Fin r) (Fin r) F) :=
  (1 - D.face K * B) * (D.lift K B)⁻¹

namespace located
variable (h : D.located K) (b : CrossInverse (D.face K) B)
include h b

theorem diag_fixed : D.diagPart (D.face K * B) = D.face K * B := by
  rw [← h.diag b,mask_mask]

theorem tri_lift : D.Tri (D.lift K B) := by
  rw [lift,← h.diag b]
  exact ((tri_one D).add (h.tri b)).sub (h.tri b).mask

theorem diag_lift : D.diagPart (D.lift K B) = 1 := by
  rw [lift,mask_sub,mask_add,mask_one,h.diag b,h.diag_fixed b,add_sub_cancel_right]

theorem unit_lift : IsUnit (D.lift K B) := by
  rw [(h.tri_lift b).unit,h.diag_lift b]
  exact isUnit_one

theorem tri_project : D.Tri (D.project K B) := by
  apply Tri.mul _ ((h.tri_lift b).inverse (h.unit_lift b))
  rw [← h.diag b]
  exact (tri_one D).sub (h.tri b).mask

theorem diag_project : D.diagPart (D.project K B) = 1 - D.face K * B := by
  have eq : D.project K B * D.lift K B = 1 - D.face K * B := by
    rw [Prices.project,Matrix.mul_assoc,Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (h.unit_lift b)),Matrix.mul_one]
  have u := congrArg D.diagPart eq
  rw [(h.tri_project b).diag_mul (h.tri_lift b),h.diag_lift b,Matrix.mul_one,mask_sub,
    mask_one,h.diag_fixed b] at u
  exact u

theorem cleared : D.face (D.project K B * K) = 0 := by
  rw [h.project (h.tri_project b),h.diag_project b,Matrix.sub_mul,Matrix.one_mul,b.cover,sub_self]

end located

end

end NR53.Prices
