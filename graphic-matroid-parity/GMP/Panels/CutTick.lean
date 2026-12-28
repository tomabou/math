import GMP.Panels.CutMerge
import GMP.Panels.Bounded
import GMP.Structures.Auto

/-!
# Scanning the compressed Euler list

One scalar rank is appended for every newly forbidden position.
An inactive head contributes no rank to the result.
-/

namespace GMP.Panels.Cuts

open GMP.Cost

abbrev State := (ℕ × ℕ) × Links × Array ℕ

def forward (z : ℕ × ℕ) : Run ℕ :=
  branch (Cost.eq z.2 0) (fun _ => Cost.add z.1 1) (fun _ => ret z.2)

def tick (z : ℕ × State) : Run (State × Bool) :=
  let e := z.2.1.1
  let i := z.2.1.2
  let a := z.2.2.1
  let r := z.2.2.2
  branch (Cost.le e i) (fun _ => ret (z.2,true)) fun _ =>
  Cost.bind (Cost.read a i 0) fun u =>
  Cost.bind (forward (i,u)) fun j =>
  Cost.bind (edit (((e,j),(i,u),r),a) i 1) fun v =>
  branch (Cost.eq v.1.2.1.2 0)
    (fun _ =>
      let q := frame Cost.appendCell ((v.1.1,v.2),v.1.2.2,v.1.2.1.1)
      (((q.1.1.1,q.1.1.2,q.1.2),false),q.2))
    (fun _ => ret ((v.1.1,v.2,v.1.2.2),false))

def run (len j : ℕ) (z : State) := untilFrom (fun x y => tick (x,y)) len j z

variable {K : Type} [Field K] [DecidableEq K]

theorem forward_expr : Expr K forward := by certify_cost
theorem tick_checked : Checked K tick := by
  certify_cost [forward_expr (K := K),Checked.frame (F := K) (W := (ℕ × ℕ) × Links)
    (Checked.appendCell (.scalar .index))]

variable {a b : Links} {e i j k len : ℕ} {xs : List ℕ}

def added (a : Links) (i : ℕ) (r : Array ℕ) :=
  if Live a i then r.push i else r

def scanned (a : Links) (i : ℕ) := a.setIfInBounds i 1

def bill (a : Links) (i : ℕ) := if Live a i then 16 else 11

theorem tick_eq (a : Links) (r : Array ℕ) (j : ℕ) (lt : i < e) :
    tick (j,(e,i),a,r) =
      ((((e,jump a i),scanned a i,added a i r),false),bill a i) := by
  by_cases yes : a[i]?.getD 0 = 0 <;>
    simp [tick,forward,Cost.bind,Cost.eq,Cost.add,Cost.le,Cost.read,branch,ret,frame,
      Cost.appendCell,edit,Cost.write,jump,Live,read,scanned,added,bill,not_le_of_gt lt,yes]

theorem run_done (a : Links) (r : Array ℕ) (j len : ℕ) (le : e ≤ i) :
    run (len+1) j ((e,i),a,r) = (((e,i),a,r),4) := by
  simp [run,untilFrom,tick,branch,Cost.le,le,ret]

theorem run_step (a : Links) (r : Array ℕ) (j len : ℕ) (lt : i < e) :
    let z := run len (j+1) ((e,jump a i),scanned a i,added a i r)
    run (len+1) j ((e,i),a,r) = (z.1,bill a i+3+z.2) := by
  simp only [run,untilFrom,tick_eq a r j lt,Bool.false_eq_true,ite_false]

theorem read_scan (a : Links) (i x : ℕ) : read (scanned a i) x =
    if i = x ∧ i < a.size then 1 else read a x := by
  by_cases e : i = x
  · subst x
    by_cases h : i < a.size <;> simp [scanned,read,Array.setIfInBounds,h]
  · simp [scanned,read,e]

theorem Crossed.cons (c : Crossed (scanned a i) b xs) (ok : i < a.size) :
    Crossed a b (i::xs) := by
  refine ⟨c.size.trans Array.size_setIfInBounds,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · by_cases f : x ∈ xs
      · exact c.off _ f
      · simp [Live,c.other x f,read_scan,ok]
    · exact c.off _ m
  · intro x hx
    rw [List.mem_cons,not_or] at hx
    obtain ⟨ne,m⟩ := hx
    rw [c.other x m,read_scan,ite_eq_right (fun e => ne e.1.symm)]

end GMP.Panels.Cuts
