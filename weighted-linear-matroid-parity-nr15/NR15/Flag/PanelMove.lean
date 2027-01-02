import NR15.Flag.PanelShift

/-! A whole path of physical responses can be obtained in
either direction from the increments on its interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Replay
open NR53 NR15.Run Roster Finset Lane
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}


variable {x : Data F}
local notation "X" => Prod.fst (Prod.fst x)
local notation "C" => change x
local notation "r" => Change.probe C
local notation "w" => Change.aim C

theorem sum_steps (n : ℕ) {q y : ℕ → F}
    (h : ∀ t < n, q t + y t = q (t+1)) :
    q 0 + ∑ t ∈ range n, y t = q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,← add_assoc,ih (fun t u => h t (by omega)),h _ (by omega)]

variable (u : Valid x.1.1 n c p)
  (a : i < x.1.1.1.1.1.1) (b : j < x.1.1.1.1.2.1.1)
  (single : Set.InjOn x.1.1.1.1.1.2 (range x.1.1.1.1.1.1))
  (distinct : Set.InjOn x.1.1.1.1.2.1.2 (range x.1.1.1.1.2.1.1))
include u a b single distinct

theorem cell_result :
    shift x ((r).2 j) ((w).2 i) =
      if x.2.1 then x.2.2 ((r).2 j) ((w).2 i) -
        ∑ t ∈ range (len (X).1), delta X x.1.2 i j t
      else x.2.2 ((r).2 j) ((w).2 i) +
        ∑ t ∈ range (len (X).1), delta X x.1.2 i j t := by
  rw [shift,Change.at_cell (x:=C) a b single distinct,Change.read]
  have h : Change.cells C i j = run X x.1.2 i j := rfl
  rw [h,u.correct a b]
  rfl

theorem along {q : ℕ → F}
    (path : ∀ t < len (X).1, q t + delta X x.1.2 i j t = q (t+1))
    (start : x.2.2 ((r).2 j) ((w).2 i) = (if x.2.1 then q (len (X).1) else q 0)) :
    shift x ((r).2 j) ((w).2 i) = if x.2.1 then q 0 else q (len (X).1) := by
  have h := sum_steps _ path
  rw [cell_result u a b single distinct,start]
  split
  · exact sub_eq_of_eq_add h.symm
  exact h

end NR15.Flag.Replay
