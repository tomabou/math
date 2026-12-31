import NR53.BundlePrice
import NR53.FrontMany

/-! Delete every positive-slack contact in one pass. The source
is kept as an ordinary per-axis array. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Skew Wedge Matrix Finset
variable {F U H : Type} [Field F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Data F} {v : Mem ℤ}

section

def trimCell (x : Data F) (v : Mem ℤ) (i j : ℕ) : F :=
  if v i + v j = 0 then x.2.2.1 i j else 0

def trim (x : Data F) (v : Mem ℤ) : Data F :=
  (x.1,x.2.1,rectangle x.1.2 x.1.1 (trimCell x v),x.2.2.2)

def evalAt (n : ℕ) (v : Mem ℤ) := fun i : Fin n => v i.val

def trimmed (D : Family F (Fin n) U) (v : Mem ℤ) : Family F (Fin n) U :=
  { D with
    B := tightMatrix (evalAt n v) (matrixForm D.form)
    form := tight_alt _ _ }

def newHubs (R : Hubs D H) (v : Mem ℤ) : Hubs (trimmed D v) H :=
  ⟨R.ofAxis,R.hub,R.tip,R.own,R.diff,R.cover,R.exists_tip,R.direction⟩

omit [Fintype U] in
theorem trim_at (D : Family F (Fin n) U) (v : Mem ℤ) (i j : Fin n) :
    (trimmed D v).B i j = if v i.val + v j.val = 0 then D.B i j else 0 := by
  simp only [trimmed,tightMatrix,of_apply,matrix_at,evalAt]

def Covers (D : Family F (Fin n) U) (v : Mem ℤ) :=
  ∀ i j, D.B i j ≠ 0 → 0 ≤ v i.val + v j.val

def QuietAt (D : Family F (Fin n) U) (v : Mem ℤ) :=
  ∀ i, D.c i ≠ 0 → v i.val = 0

variable [DecidableEq F]

omit [DecidableEq F] [Fintype U] in
theorem InputOK.trimmed_ok (a : InputOK R x) (v : Mem ℤ) :
    InputOK (newHubs R v) (trim x v) := by
  refine ⟨a.length,a.bound,a.hub,?_,a.input,?_,a.mono⟩
  · intro i j
    rw [trim_at,← a.mat]
    have bi : i.val < x.1.1 := by rw [a.length]; exact i.isLt
    have bj : j.val < x.1.1 := by rw [a.length]; exact j.isLt
    by_cases p : i.val < x.1.2
    · simp only [edge,trim,p,↓reduceIte,rectangle_in _ p bj,trimCell]
    by_cases t : j.val < x.1.2
    · simp only [edge,trim,p,t,↓reduceIte,rectangle_in _ t bi,trimCell,add_comm (v j.val)]
      split <;> simp
    · simp [edge,trim,p,t]
  · intro i j h
    apply a.color
    rw [trim_at] at h
    split at h
    · exact h
    · exact False.elim (h rfl)

end

/-! Assemble and scan a tight table with an explicit cost in
terms of its two dimensions, including a side of size zero. -/
section
variable [DecidableEq F] {I : Type*} {T : I → ℝ}

abbrev PricedData (F : Type) := Data F × Mem ℤ
def aspect (x : Data F) : ℝ := (x.1.1+1:ℝ)*(x.1.2+1:ℝ)

omit [DecidableEq F] [Field F] in
theorem aspect_bound (x : Data F) : 1 ≤ aspect x :=
  one_le_mul_of_one_le_of_one_le (by simp) (by simp)

omit [DecidableEq F] [Field F] in
theorem aspect_box (x : Data F) :
    (x.1.2:ℝ) ≤ aspect x ∧ (x.1.1:ℝ) ≤ aspect x ∧
    (x.1.2:ℝ)*x.1.1 ≤ aspect x :=
  box_le (b := x.1.2+1) (t := x.1.1+1) (by omega) (by omega) (by omega) (by omega)
    (by simp [aspect,mul_comm])

theorem paid_trim (x : I → PricedData F) :
    Paid F x (fun i => trim (x i).1 (x i).2) (fun i => aspect (x i).1) := by
  have b : Budget (fun i => aspect (x i).1) := fun i => aspect_bound _
  have u := Fixed.var (F := F) (X := PricedData F)
  have y := Fixed.var (F := F) (X := (PricedData F × ℕ) × ℕ)
  have v := y.fst.fst.snd
  have i := y.fst.snd
  have j := y.snd
  have l := ((v.get i).plus (v.get j)).sameInt (.int 0)
  have cell := Fixed.by_test l ((y.fst.fst.fst.snd.snd.fst.get i).get j) (.lit 0)
  have dims := u.fst.fst
  have m := dims.snd.payRect dims.fst cell x b (fun i => aspect_box _)
  exact (dims.paid x b).pair ((u.fst.snd.fst.paid x b).pair (m.pair
    (u.fst.snd.snd.snd.paid x b)))

end

end NR53.Front
