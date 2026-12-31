import NR53.InitLabPeriodPath

/-! A push moves the old head to a saved cell, a pop does the reverse, and resizing changes only the current length. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}

theorem level_pop (h : Pile F) (d : ℕ) :
    lengthAt (Pile.pop h) d = lengthAt h (d+1) := by
  cases d with
  | zero => rfl
  | succ d =>
    simp only [lengthAt,Pile.pop,Nat.succ_ne_zero,ite_false,Nat.sub_sub]
    rw [Nat.add_comm 1 (d+1)]

theorem path_pop (h : Pile F) (d : ℕ) :
    pathLength h (d+1) = h.1 + pathLength (Pile.pop h) d := by
  induction d with
  | zero => rw [path_next,path_zero,path_zero,zero_add,add_zero];rfl
  | succ d ih =>
    rw [path_next,ih,path_next (Pile.pop h),level_pop,add_assoc]

theorem path_resize (h : Pile F) (d t : ℕ) :
    pathLength (Pile.resize h t) (d+1) = t + pathLength (Pile.pop h) d :=
  path_pop _ _

theorem path_same (v : Pile.Same h g) (l : d ≤ h.2.1+1) :
    pathLength h d = pathLength g d := by
  apply sum_congr rfl
  intro i a
  have r := mem_range.mp a
  by_cases w : i = 0
  · subst i;exact v.len
  rw [lengthAt,lengthAt,ite_eq_right w,ite_eq_right w,v.cells _ (by omega),v.height]

theorem path_add (h : Pile F) (t k : ℕ) (v : F) (w : Data F) (i : ℕ)
    (l : d ≤ h.2.1+1) : pathLength (Pile.add h t k v w i) (d+1) = t + pathLength h d := by
  rw [path_pop,← path_same (Pile.previous h t k v w i) l]
  rfl

end NR53.Branched.Rescan.Period
