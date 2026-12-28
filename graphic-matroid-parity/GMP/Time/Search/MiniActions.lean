import GMP.Time.Search.MiniMotion

/-!
# Atomic steps of the local reservation calendar
-/

namespace GMP.Search.Mini.Local

open GMP.Cost GMP.Queries.Digit

abbrev Chosen := Input × ℕ × ℕ

def issue (z : Chosen) : Run Reply :=
  let t := z.1.1.1
  let m := z.1.2
  Cost.bind (date (z.1.1.2.1,z.2)) fun d =>
  Cost.bind (stamp (t,m.2.1,z.2)) fun r =>
  Cost.bind (branch (Cost.eq d z.1.1.2.2.2.2)
    (fun _ => stamp (t,m.2.2,z.2)) (fun _ => ret m.2.2)) fun a =>
  ret (((m.1,r,a),false,d,z.2),false)

def merge (z : Chosen) : Run Reply :=
  let m := z.1.2
  Cost.bind (weld (z.1.1.1,m.1,z.2)) fun q =>
  ret (((q,m.2),true,z.1.1.2.2.2.2,z.2),false)

def advance (z : Input) : Run Reply :=
  Cost.bind (front z) fun h =>
  branch (ret h.1) (fun _ => merge (z,h.2))
    (fun _ => ret ((z.2,false,0,0,0),true))

def pulse (z : Input) : Run Reply :=
  Cost.bind (wanted z) fun w =>
  branch (ret w.1) (fun _ => issue (z,w.2)) (fun _ => advance z)

theorem issue_expr : Expr Bit issue := by certify_cost [date_expr,stamp_expr]
theorem merge_expr : Expr Bit merge := by certify_cost [weld_expr]
theorem advance_expr : Expr Bit advance := by certify_cost [front_expr,merge_expr]
theorem pulse_expr : Expr Bit pulse := by certify_cost [wanted_expr,issue_expr,advance_expr]

theorem merge_cost (z : Chosen) : (merge z).2 = 42 := rfl

theorem issue_cost (z : Chosen) : (issue z).2 ≤ 36 := by
  by_cases e : (date (z.1.1.2.1,z.2)).1 = z.1.1.2.2.2.2 <;>
    simp [issue,Cost.bind,date_cost,stamp_cost,branch,Cost.eq,e,ret]

theorem advance_cost (z : Input) : (advance z).2 ≤ 143 := by
  cases h : (front z).1.1 <;>
    simp [advance,Cost.bind,front_cost,h,branch,merge_cost,ret]

theorem pulse_cost (z : Input) : (pulse z).2 ≤ 216 := by
  cases h : (wanted z).1.1 <;> simp [pulse,Cost.bind,wanted_cost,h,branch,ret]
  · have := advance_cost z
    omega
  have := issue_cost (z,(wanted z).1.2)
  omega

end GMP.Search.Mini.Local

