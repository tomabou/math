import NR15.Flag.LoomCount
import NR53.WindowLists

/-! Accumulated contributions for one target interval as a
single rectangular product. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Loom
open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F]
  {X Y : Type} {ι : Type*} {δ : ℝ}
  {u v m n d i j k b w l t a c h : ℕ}
  {T V : ι → ℝ}

open Dyad
variable {x : Board F} {y : Group F}

def marks (y : Group F) := tab false (steps y.1) (use y)
def select (y : Group F) := enumerate (marks y) (steps y.1)

theorem lists (y : Group F) : Lists (use y) (steps y.1) (select y) := by
  have a := enumerate_spec (marks y) (steps y.1)
  have b (i) (u : i < steps y.1) : marks y i = use y i := tab_in _ _ u
  refine ⟨?_,?_,a.inject⟩
  · intro i q
    obtain ⟨h,p⟩ := a.valid i q
    exact ⟨h,(b _ h).symm.trans p⟩
  exact fun j h p => a.all j h ((b _ h).trans p)

theorem selected_size (y : Group F) : (select y).1 = inner y :=
  Windows.list_card (lists y)

def left (y : Group F) (s : Ids) :=
  rectangle (width y) s.1 fun i t => (op y.1 (s.2 t) (first y+i)).2

def right (y : Group F) (s : Ids) :=
  rectangle s.1 (cols y.1) fun t j => y.1.2.2.1 (s.2 t) (y.1.2.2.2 j) (base y (s.2 t))

def group (y : Group F) := Rect.multiply (left y (select y)) (right y (select y))
  (width y) (select y).1 (cols y.1)

theorem member (v : i < width y) : Inside (width y) (index y) (first y + i) := by
  rw [Inside,Nat.mul_succ,first]
  omega

theorem total (g : i < width y) (r : j < cols y.1) :
    group y i j = ∑ t ∈ used y, value y.1 t (first y+i) j := by
  rw [group,Rect.multiply_in g r,dot]
  have h := Windows.list_sum (lists y) (fun t => value y.1 t (first y+i) j)
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro t _
  have c := use_iff.mp ((lists y).valid _ t.isLt).2
  rw [left,right,rectangle_in _ g t.isLt,rectangle_in _ t.isLt r]
  rw [value,(c.1 _ (member g)).2]

end NR15.Flag.Loom
