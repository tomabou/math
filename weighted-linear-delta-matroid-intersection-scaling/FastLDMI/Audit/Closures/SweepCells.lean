import FastLDMI.Audit.Closures.Offset
import FastLDMI.Blocking.Solve

/-!
# Both ranges of the blocking sweep

The first successful column ends its row. A successful row decrements
the target while a miss leaves it unchanged. On each continuation the
unit for the next list position is the offset increment.
-/
namespace FastLDMI.Audit.Intervals
open MM Blocking.Root
variable {K : Type} [Field K] [DecidableEq K] {n : ℕ} {s : Shape n}

def columns (g : Seed) (x : Fin n) (j : Offset n) (u : Machine K s) : Machine.Output K s :=
  if h : j.val < n then
    let z := Machine.attempt g u (x,⟨j.val,h⟩)
    match z.value.2 with
    | some _ => ⟨z.value,1+1+2+1+z.cost+1+1+1⟩
    | none =>
      let r := columns g x (after j h) z.value.1
      ⟨r.value,1+1+2+1+z.cost+1+1+1+1+1+r.cost⟩
  else ⟨(u,none),1+1+2⟩
termination_by n-j.val
decreasing_by unfold after;simp only;omega

theorem columns_ok (g : Seed) (x : Fin n) (j : Offset n) (u : Machine K s) :
    columns g x j u = Machine.row g x (left j) u := by
  rw [columns]
  by_cases h : j.val < n
  · rw [dif_pos h,left_ok j h,Machine.row]
    simp only [columns_ok g x (after j h)]
    cases (Machine.attempt g u (x,⟨j.val,h⟩)).value.2 <;> rfl
  rw [dif_neg h,left_nil j h,Machine.row]
termination_by n-j.val
decreasing_by all_goals unfold after;simp only;omega

def rows (g : Seed) (i : Offset n) (u : Machine K s) (target : ℕ) : Machine.Packet K s :=
  if h : i.val < n then
    match target with
    | 0 => ⟨(u,[]),1+1+1+2⟩
    | r+1 =>
      let z := columns g ⟨i.val,h⟩ 0 u
      match z.value.2 with
      | none =>
        let y := rows g (after i h) z.value.1 (r+1)
        ⟨y.value,1+1+1+1+1+z.cost+1+1+1+1+1+y.cost⟩
      | some a =>
        let y := rows g (after i h) z.value.1 r
        ⟨(y.value.1,a :: y.value.2),1+1+1+1+1+z.cost+1+1+1+1+1+1+y.cost+2+2+2⟩
  else ⟨(u,[]),1+1+2⟩
termination_by n-i.val
decreasing_by all_goals unfold after;simp only;omega

theorem rows_ok (g : Seed) (i : Offset n) (u : Machine K s) (target : ℕ) :
    rows g i u target = Machine.sweep g (left i) u target := by
  rw [rows]
  by_cases h : i.val < n
  · rw [dif_pos h,left_ok i h]
    cases target with
    | zero => rfl
    | succ r =>
      rw [Machine.sweep]
      simp only [columns_ok,left_zero,rows_ok g (after i h)]
      cases (Machine.row g ⟨i.val,h⟩ (List.finRange n) u).value.2 <;> rfl
  rw [dif_neg h,left_nil i h,Machine.sweep]
termination_by n-i.val
decreasing_by all_goals unfold after;simp only;omega

def run (g : Seed) (s : Shape n) (r : ℕ) (w : Board K s) : Result (List (Move s)) :=
  let u := Machine.init s w
  let z := rows g 0 u.value r
  ⟨z.value.2,2+u.cost+1+1+1+z.cost+1+1⟩

theorem run_ok (g : Seed) (s : Shape n) (r : ℕ) (w : Board K s) :
    run g s r w = solve g s r w := by
  simp only [run,solve,rows_ok,left_zero]

end FastLDMI.Audit.Intervals
