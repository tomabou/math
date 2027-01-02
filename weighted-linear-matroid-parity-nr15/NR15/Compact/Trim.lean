import NR15.Compact.Rows

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Compact

open NR53 NR15.Shear Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {n i j k l t u N D H b c : ℕ} {δ : ℝ}
  {g : Mem Bool} {x : Chart F} {A : Grid F} {q : Grid ℤ}
variable {d : Directory}


def pointer (d : Directory) (x : Chart F) (k : ℕ) :=
  if mask d (tip x k) then whereIs d (tip x k) else 0

def trim (d : Directory) (x : Chart F) : Chart F :=
  (((count d,cols x),len x,limit x),
    (tab 0 (len x) (pointer d x),tab (fun _ => 0) (count d) (fun i => coef x (row d i))),
    ((fun _ => 0),bands x),tab (fun _ => 0) (count d) (fun i => old x (row d i)))

def merge (d : Directory) (x : Chart F) (A : Grid F) :=
  tab (fun _ => 0) (size x) (fun i => if mask d i then A (whereIs d i) else old x i)

def output (d : Directory) (x : Chart F) :=
  merge d x (applied (trim d x))

theorem in_tip (d : Directory) (e : k < len x) :
    tip (trim d x) k = pointer d x k := tab_in _ _ e

theorem in_coef (x : Chart F) (e : i < count d) :
    coef (trim d x) i = coef x (row d i) := tab_in (fun _ => 0) (fun j => coef x (row d j)) e

theorem in_old (x : Chart F) (e : i < count d) :
    old (trim d x) i = old x (row d i) := tab_in (fun _ => 0) (fun j => old x (row d j)) e

structure Closed (d : Directory) (x : Chart F) : Prop extends Runs d (size x) where
  positive : 0 < count d
  live : ∀ k < len x, ∀ i < size x, coef x i k ≠ 0 → mask d i ∧ mask d (tip x k)

namespace Closed
variable (y : Closed d x)
include y

theorem atTip (z : Regular x) (e : k < len x) (v : mask d (tip x k)) :
    tip (trim d x) k < count d ∧ row d (tip (trim d x) k) = tip x k := by
  rw [in_tip d e,pointer,ite_eq_left v]
  exact y.right _ (z.inside _ e) v

theorem regular (z : Regular x) : Regular (trim d x) := by
  have t (k) (e : k < len x) : tip (trim d x) k < count d := by
    by_cases v : mask d (tip x k)
    · exact (y.atTip z e v).1
    rw [in_tip d e,pointer,ite_eq_right v]
    exact y.positive
  refine ⟨t,?_⟩
  intro k e
  rw [in_coef _ (t k e)]
  by_contra v
  have r := (y.live k e _ (y.valid _ (t _ e)).1 v).2
  exact v (by rw [(y.atTip z e r).2,z.diag _ e])

end Closed


end NR15.Compact
