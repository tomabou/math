import GMP.Time.Search.MiniMotion

/-!
# Inserting a high position on its actual turn

The new contact graph has only one high row. Its earliest external
neighbor has least date, so one date check is sufficient even when
there are many neighbors on future days.
-/

namespace GMP.Search.Mini.Local.Turn

open GMP.Cost GMP.Queries.Digit

abbrev Parts := ℕ × ℕ
abbrev Request := Control × Parts
abbrev Reply := Drain.Reply Parts Signal

structure State where
  work : Rel
  scan : Rel

structure Valid (k : ℕ) (p : Parts) (s : State) : Prop where
  work : Equivalence s.work
  scan : Equivalence s.scan
  forward : Represents k p.1 s.work
  current : Represents k p.2 s.scan

def waiting (b : System) (s : State) := subR b.edges s.scan
def first (b : System) (s : State) := earliest b.k (waiting b s) b.keys b.keys
def done (b : System) (s : State) :=
  ¬ anyR b.k (waiting b s) ∨
  ∃ x < b.k, ∃ y < b.k, first b s x y ∧ b.date x y ≠ b.day

def join (s : State) (x y : ℕ) : State := ⟨joinR s.work x y,joinR s.scan x y⟩

inductive Act (b : System) : State → Signal → State → Prop
| merge {s : State} {x y : ℕ} (hx : x < b.k) (hy : y < b.k)
    (p : first b s x y) (d : b.date x y = b.day) :
    Act b s (true,b.day,x,y) (join s x y)

abbrev History (b : System) := Drain.Trace (Act b) (done b)
noncomputable def left (k : ℕ) (s : State) := remaining k s.scan

def front (z : Request) : Run Choice :=
  let t := z.1.1
  let order := z.1.2.2.2.1
  Cost.bind (exclude (t,z.1.2.2.1,z.2.2)) fun r =>
  Cost.bind (firstMask (t,r,order,order)) fun q => pick (t,q)

def merge (z : Request × ℕ × ℕ) : Run Reply :=
  let t := z.1.1.1
  Cost.bind (weld (t,z.1.2.1,z.2)) fun a =>
  Cost.bind (weld (t,z.1.2.2,z.2)) fun c =>
  ret (((a,c),true,z.1.1.2.2.2.2,z.2),false)

def halt (p : Parts) : Run Reply := ret ((p,false,0,0,0),true)

def check (z : Request × ℕ × ℕ) : Run Reply :=
  Cost.bind (date (z.1.1.2.1,z.2)) fun d =>
  branch (Cost.eq d z.1.1.2.2.2.2) (fun _ => merge z) (fun _ => halt z.1.2)

def pulse (z : Request) : Run Reply :=
  Cost.bind (front z) fun h =>
  branch (ret h.1) (fun _ => check (z,h.2)) (fun _ => halt z.2)

theorem front_expr : Expr Bit front := by certify_cost [exclude_expr,firstMask_expr,pick_expr]
theorem merge_expr : Expr Bit merge := by certify_cost [weld_expr]
theorem halt_expr : Expr Bit halt := by certify_cost
theorem check_expr : Expr Bit check := by certify_cost [date_expr,merge_expr,halt_expr]
theorem pulse_expr : Expr Bit pulse := by certify_cost [front_expr,check_expr,halt_expr]

theorem front_cost (z : Request) : (front z).2 = 92 := rfl
theorem merge_cost (z : Request × ℕ × ℕ) : (merge z).2 = 84 := rfl

theorem check_cost (z : Request × ℕ × ℕ) : (check z).2 ≤ 92 := by
  by_cases e : (date (z.1.1.2.1,z.2)).1 = z.1.1.2.2.2.2 <;>
    simp [check,Cost.bind,date_cost,merge_cost,branch,Cost.eq,e,halt,ret]

theorem pulse_cost (z : Request) : (pulse z).2 ≤ 186 := by
  cases h : (front z).1.1 <;> simp [pulse,Cost.bind,front_cost,h,branch,halt,ret]
  have := check_cost (z,(front z).1.2)
  omega

end GMP.Search.Mini.Local.Turn

