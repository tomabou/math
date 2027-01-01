import FastLDMI.Motion.Direction

/-!
# A sparse basis update with an explicit inverse
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Motion
open Polar Port Star Scan
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {m : V → V} {B : Matrix V V K} {t : Finset V} {i j a : V}
  {q : V → ℤ} {c : ℤ} {d : Decision V K}

namespace Decision
variable (d)

def mix : Matrix V V K := Matrix.of fun i j => if d.group j = i then d.rate j else 0
def forward := 1 + d.mix
def back := 1 - d.mix
def transformed (B : Matrix V V K) := d.backᵀ * B * d.back
def next (m : V → V) (q : V → ℤ) (l : ℤ) := fun i => q i + l * d.step m i

omit [Fintype V] in
theorem entry (i j : V) : d.back i j = d.column j i := by
  simp only [back,sub_apply,one_apply,mix,of_apply,column,Scan.col,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Star.delta]
  by_cases e : d.group j = i <;> simp [e,eq_comm]

theorem form (B : Matrix V V K) (i j : V) :
    d.transformed B i j = d.column i ⬝ᵥ B *ᵥ d.column j := by
  rw [transformed,Matrix.mul_assoc]
  simp only [Matrix.mul_apply,transpose_apply,entry,
    dotProduct,mulVec]

theorem skew (e : Alt B) : Alt (d.transformed B) := by
  constructor
  · intro i; rw [form,alternating e]
  · intro i j; rw [form,form,alternate e]

end Decision

namespace Shape
variable (u : Shape m t d)
include u

theorem square : d.mix * d.mix = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  simp only [Decision.mix,of_apply,Decision.rate]
  split_ifs <;> simp <;> grind [u.fix]

theorem forward_back : d.forward * d.back = 1 := by
  rw [Decision.forward,Decision.back,Matrix.add_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_one,u.square,sub_zero,sub_add_cancel]

theorem unit : IsUnit d.forward.det := by
  apply IsUnit.of_mul_eq_one _ (b := d.back.det)
  rw [← det_mul,u.forward_back,det_one]

theorem inv : d.forward⁻¹ = d.back := Matrix.inv_eq_right_inv u.forward_back

omit [Fintype V] in
theorem scoped_col (n : d.back i j ≠ 0) : d.group i = d.group j := by
  by_cases e : i = j
  · rw [e]
  by_cases f : d.group j = i
  · rw [← f,u.fix]
  exact (n (by simp [Decision.back,Decision.mix,e,f])).elim

end Shape

namespace Grading
variable (w : Grading q c d)
include w

omit [Fintype V] in
theorem mix (n : d.mix i j ≠ 0) : q i = q j := by
  unfold Decision.mix at n
  rw [of_apply] at n
  by_cases e : d.group j = i
  · rw [if_pos e] at n
    rw [← e]
    apply w.mono
    intro g; exact n (by simp [Decision.rate,g])
  exact (n (if_neg e)).elim

omit [Fintype V] in
theorem entry (n : d.back i j ≠ 0) : q i = q j := by
  by_cases e : i = j
  · rw [e]
  apply w.mix
  intro z; exact n (by simp [Decision.back,z,e])

omit [Fintype V] in
theorem respects : Respects q q d.back := fun {_ _} n => (w.entry n).le

omit [Fintype V] in
theorem lead_eq : lead q q d.back = d.back := by
  ext i j
  rw [lead_apply]; split; rfl
  exact Eq.symm (by by_contra n; exact (by assumption : q i ≠ q j) (w.entry n))

theorem transport (e : Respects (-q) q B) : Respects (-q) q (d.transformed B) :=
  (w.respects.transpose.mul e).mul w.respects

theorem leading (e : Respects (-q) q B) :
    tight q (d.transformed B) = d.transformed (tight q B) := by
  rw [Decision.transformed,tight,(w.respects.transpose.mul e).lead_mul w.respects,
    w.respects.transpose.lead_mul e,lead_transpose,w.lead_eq]
  rfl

theorem compatible (u : Shape m t d) : Compatible q q d.forward :=
  ⟨u.unit,(Respects.one q).add (fun {_ _} n => (w.mix n).le),rfl⟩

end Grading
end FastLDMI.Motion
