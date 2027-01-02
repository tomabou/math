import NR15.Shear.Fit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

abbrev End (F : Type) := Layout F × Grid F

def get (z : End F) (i j : ℕ) :=
  let x := z.1.1.1
  let b := z.1.1.2 i
  if b = 0 then old x i j + z.2 (z.1.2.1.2 i) j
  else z.1.2.2 (len x + (b-1)) j

def emit (z : End F) := rectangle (size z.1.1.1) (cols z.1.1.1) (get z)
def out (x : Chart F) := emit (layout x,Sweep.result (batch (layout x)))

theorem correct (d : Ready x n c p) (h : i < size x) (e : j < cols x) :
    out x i j = step x (len x) i j := by
  change rectangle (size x) (cols x) _ i j = _
  rw [rectangle_in _ h e]
  simp only [get,layout,times_in h]
  cases a : prev x i (len x) with
  | zero => exact untouched d h e a
  | succ t =>
    have y := prev_spec x i (len x)
    have v : t < len x := by have := y.1; omega
    have s := finish d.toRegular v e
    rw [y.2.1 t a] at s
    exact s


end NR15.Shear
