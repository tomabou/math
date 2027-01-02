import NR15.Shear.Read

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

def axis (x : Chart F) (t : ℕ) := tip x (if t < len x then t else t-len x)
def ask (x : Chart F) (t : ℕ) := query x (axis x t) (min t (len x))

def line (x : Chart F) (A : Grid F) (l : Lookup) :=
  tab 0 (cols x) (value x A l)

def record (x : Chart F) (t : ℕ) (A : Grid F) :=
  store A t (line x A (ask x t))

def book (x : Chart F) := scan (fun _ _ => (0:F)) (record x)
def table (x : Chart F) := book x (2*len x)

theorem axis_lt (d : Regular x) (e : t < 2*len x) : axis x t < size x := by
  unfold axis
  apply d.inside
  split <;> omega

theorem ask_length (d : Ready x n c p) (e : t < 2*len x) :
    (ask x t).2.1 ≤ c+p :=
  d.length (axis_lt d.toRegular e) (min_le_right ..)

theorem records (d : Regular x) (e : t ≤ 2*len x) : ∀ u < t, ∀ j < cols x,
    book x t u j = step x (min u (len x)) (axis x u) j := by
  induction t with
  | zero => simp
  | succ t ih =>
    have g := ih ((Nat.le_succ _).trans e)
    intro u h j b
    change store (book x t) t (line x (book x t) (ask x t)) u j = _
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with eq|lt
    · subst u
      rw [store_same,line,tab_in _ _ b]
      apply value_eq d _ b (min_le_right ..)
      intro v a k f
      have w := lt_of_lt_of_le a (min_le_left ..)
      have z := lt_of_lt_of_le a (min_le_right ..)
      simpa only [axis,ite_eq_left z,min_eq_left z.le] using g v w k f
    · rw [store_other _ _ lt.ne]
      exact g u lt j b

theorem primary (d : Regular x) : Correct x (table x) (len x) := by
  intro u h j b
  simpa only [axis,ite_eq_left h,min_eq_left h.le,table]
    using records d le_rfl u (by omega) j b

theorem finish (d : Regular x) (e : t < len x) (b : j < cols x) :
    table x (len x+t) j = step x (len x) (tip x t) j := by
  have h : len x ≤ len x+t := Nat.le_add_right _ _
  simpa only [axis,ite_eq_right h.not_gt,min_eq_right h,Nat.add_sub_cancel_left,table]
    using records d le_rfl (len x+t) (by omega) j b


end NR15.Shear
