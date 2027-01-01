import WLMI.Extension.Rational
import WLMI.PivotBits.Actual
import WLMI.PivotBits.Rational

/-!
# Intermediate coordinates of the scalar simulator

The state transition of actCode emits a column and advances the
power, including the advance after the final emitted column.
We include each of the dot-product prefixes of that final transition.
The matrix used for inversion is sent to the same ordered elimination
as in the base field.
-/
noncomputable section
namespace WLMI.Uniform.Rational
open Scalar Height PivotBits Model Finset Matrix

variable {d a b L : ℕ} {v w : Raw ℚ d} {M : Gauss.Sq ℚ d}

def Components (v : Raw ℚ d) (x : ℚ) := ∃ i, v i = x

def orbit (M : Gauss.Sq ℚ d) (v : Raw ℚ d) : ℕ → Raw ℚ d
  | 0 => v
  | m+1 => M.mulVec (orbit M v m)

theorem orbit_next (m : ℕ) : orbit M (M.mulVec v) m = orbit M v (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [orbit,ih,← orbit]

theorem column (k : ℕ) (j : Fin k) :
    produce (fun x => (x,M.mulVec x)) k v j = orbit M v j.val := by
  induction k generalizing v with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · rw [produce,Fin.cons_succ,ih]
      exact orbit_next _

def Prefixes (M : Gauss.Sq ℚ d) (v : Raw ℚ d) (x : ℚ) :=
  (∃ m ≤ d, Components (orbit M v m) x) ∨
    ∃ m < d, ∃ i s, (∑ j ∈ s, M i j * orbit M v m j) = x

theorem orbit_gate (M : Gauss.Sq ℚ d) (v : Raw ℚ d) (m : ℕ) (i : Fin d) :
    Gate (Components v) (Cells M) (m*(d+1)) (orbit M v m i) := by
  induction m generalizing i with
  | zero =>
    rw [zero_mul,orbit]
    exact Gate.read ⟨i,rfl⟩
  | succ m ih =>
    rw [orbit,mulVec,dotProduct,Nat.succ_mul,← add_assoc]
    have h := Gate.sum (S:=Components v) (C:=Cells M) (t:=m*(d+1)+1)
      (f:=fun j => M i j * orbit M v m j) univ
      fun j _ => (ih j).mul ⟨i,j,rfl⟩
    rw [card_univ,Fintype.card_fin,add_right_comm] at h
    exact h

theorem prefixes (hm : Table rational M a) (hv : Joint rational (Components v) b) :
    Joint rational (Prefixes M v) (b+d*(d+1)*(a+1)) := by
  apply hv.advance ((joint_cells _).mpr hm) (t:=d*(d+1))
  rintro x (⟨m,h,⟨i,rfl⟩⟩ | ⟨m,h,i,s,rfl⟩)
  · exact (orbit_gate M v m i).mono (Nat.mul_le_mul_right _ h)
  have hs := Gate.sum (S:=Components v) (C:=Cells M) (t:=m*(d+1)+1) s
    (f:=fun j => M i j * orbit M v m j)
    fun j _ => (orbit_gate M v m j).mul ⟨i,j,rfl⟩
  have hc := card_le_univ s
  rw [Fintype.card_fin] at hc
  exact hs.mono (le_trans (b:=(m+1)*(d+1)) (by rw [Nat.succ_mul]; omega)
    (Nat.mul_le_mul_right _ h))

theorem matrix_height (hm : Table rational M a) (hv : Joint rational (Components v) b) :
    Table rational (act M v) (b+d*(d+1)*(a+1)) := by
  apply (joint_cells _).mp
  apply (prefixes hm hv).sub
  rintro _ ⟨i,j,rfl⟩
  left
  refine ⟨j.val,j.isLt.le,i,?_⟩
  rw [act,Matrix.of_apply,column]

theorem companion_height (c : Uniform.Ticket d) : Table rational (companion ℚ c) (3*d+2) := by
  have h1 := rational.mono (Nat.zero_le (3*d+2)) rational.one
  refine ⟨1,one_ne_zero,h1,fun i j => ?_⟩
  rw [one_mul,companion,Matrix.of_apply]
  split
  · exact ⟨_,Equation.adjusted_bound (d:=d) (c i).val (c i).isLt,by simp [adjust]⟩
  split
  · exact h1
  · exact rational.zero _

def PartialDots (M : Gauss.Sq ℚ d) (v : Raw ℚ d) (x : ℚ) :=
  ∃ i s, (∑ j ∈ s, M i j * v j) = x

theorem dots (hm : Table rational M a) (hv : Joint rational (Components v) b) :
    Joint rational (PartialDots M v) (a+b+d) := by
  obtain ⟨D,hD,h₁,hm⟩ := hm
  obtain ⟨E,hE,h₂,hv⟩ := hv
  refine ⟨D*E,mul_ne_zero hD hE,rational.mono (Nat.le_add_right _ d)
    (rational.times h₁ h₂),?_⟩
  rintro _ ⟨i,s,rfl⟩
  rw [mul_sum]
  have hc := card_le_univ s
  rw [Fintype.card_fin] at hc
  apply rational.mono (Nat.add_le_add_left hc _)
  apply rational.sum_bound
  intro j _
  rw [mul_mul_mul_comm]
  exact rational.times (hm i j) (hv _ ⟨j,rfl⟩)

theorem contains_output (M : Gauss.Sq ℚ d) (v : Raw ℚ d) :
    ∀ x, Components (M.mulVec v) x → PartialDots M v x := by
  rintro _ ⟨i,rfl⟩
  exact ⟨i,univ,rfl⟩

theorem unit_height (d : ℕ) : Joint rational (Components (unit ℚ d)) 0 := by
  refine ⟨1,one_ne_zero,rational.one,?_⟩
  rintro _ ⟨i,rfl⟩
  rw [one_mul,unit]
  split
  · exact rational.one
  · exact rational.zero _

theorem inv_zero_ok (hm : Table rational M a) :
    Table rational M⁻¹ (d*(a+d)) := by
  by_cases he : M.det = 0
  · rw [Matrix.nonsing_inv_apply_not_isUnit M (by rw [he];simp)]
    refine ⟨1,one_ne_zero,rational.mono (Nat.zero_le _) rational.one,?_⟩
    intro i j
    rw [Matrix.zero_apply,mul_zero]
    exact rational.zero _
  simpa only [Fintype.card_fin,show rational.loss = 0 from rfl,add_zero] using hm.inverse he

def shiftCost (d b : ℕ) := b+d*(d+1)*(3*d+2+1)

/-- Includes zero arguments to the total inverse and the partial dot
products actually evaluated by the simulator's timesCode and invertCode. -/
theorem scalar_components (c : Uniform.Ticket d)
    (hv : Joint rational (Components v) b) (hw : Joint rational (Components w) a) :
    let M := companion ℚ c
    let u := shiftCost d b
    Joint rational (Prefixes M v) u ∧ Table rational (act M v) u ∧
    Joint rational (PartialDots (act M v) w) (u+a+d) ∧
    Table rational (act M v)⁻¹ (d*(u+d)) ∧
    Joint rational (PartialDots (act M v)⁻¹ (unit ℚ d)) (d*(u+d)+d) := by
  have hm := companion_height c
  have ht := matrix_height hm hv
  exact ⟨prefixes hm hv,ht,dots ht hw,inv_zero_ok ht,dots (inv_zero_ok ht) (unit_height d)⟩

theorem elimination (c : Uniform.Ticket d) (hd : 0 < d)
    (P : Gauss.Scheme ℚ (2*d) L) (hv : Joint rational (Components v) b) :
    Table rational ((Gauss.eliminate P hd le_rfl le_rfl).inv
      (act (companion ℚ c) v)) (budget rational (4*d) (shiftCost d b)) :=
  eliminate_bound P hd le_rfl le_rfl (matrix_height (companion_height c) hv)

end WLMI.Uniform.Rational
