import GMP.Queries.Ordered.Window

/-!
# Computing a name and a scan range

Each of the four lower bounds is a paid binary search in the
same array. The scalar arithmetic after the searches computes
both outputs. The directory is returned intact.
-/

namespace GMP.Queries.Ordered

open GMP.Cost Keys

abbrev Request := ℕ × ℕ × ℕ × ℕ
abbrev Counts := ℕ × ℕ × ℕ × ℕ
abbrev Response := ℕ × ℕ × ℕ

def bounds (s : Table × Request) : Run ((Table × Request) × Counts) :=
  Cost.bind (frame find (s.2,s.1,s.2.1)) fun v =>
  Cost.bind (frame find ((v.1,v.2.2),v.2.1.1,v.1.2.1)) fun z =>
  Cost.bind (frame find ((z.1.1,z.1.2,z.2.2),z.2.1.1,z.1.1.2.2.2)) fun r =>
  Cost.bind (Cost.add r.1.1.2.2.2 1) fun q =>
  let a := frame find ((r.1.1,r.1.2.1,r.1.2.2,r.2.2),r.2.1.1,q)
  (((a.1.2.1.1,a.1.1.1),a.1.1.2.1,a.1.1.2.2.1,a.1.1.2.2.2,a.1.2.2),a.2)

def width (r : ℕ × Counts) :=
  Cost.bind (Cost.sub r.2.2.1 r.2.1) fun n =>
  Cost.bind (Cost.div n r.1) fun k =>
  Cost.add k 1

def inBlock (x lo w : ℕ) :=
  Cost.bind (Cost.sub x lo) fun i => Cost.div i w

def spanSize (w n : ℕ) :=
  branch (Cost.lt 1 w)
    (fun _ => branch (Cost.le w n) (fun _ => ret w) (fun _ => ret n))
    (fun _ => ret 0)

def calculate (x : ℕ × Counts) :=
  Cost.bind (width x) fun w =>
  Cost.bind (inBlock x.2.2.2.1 x.2.1 w) fun f =>
  Cost.bind (Cost.sub x.2.2.2.2 1) fun upper =>
  Cost.bind (inBlock upper x.2.1 w) fun l =>
  Cost.bind (Cost.add f l) fun id =>
  Cost.bind (Cost.mul f w) fun shift =>
  Cost.bind (Cost.add x.2.1 shift) fun base =>
  Cost.bind (Cost.sub x.2.2.1 base) fun left =>
  Cost.bind (spanSize w left) fun n =>
  ret (id,base,n)

def inspect (s : Table × Request) : Run ((Table × Request) × Response) :=
  Cost.bind (bounds s) fun z =>
  Cost.bind (calculate (z.1.2.2.2.1,z.2)) fun r => ret (z.1,r)

theorem bounds_checked : Checked Bit bounds := by certify_cost [find_checked]
theorem calculate_expr : Expr Bit calculate := by certify_cost
theorem inspect_checked : Checked Bit inspect := by certify_cost [bounds_checked,calculate_expr]

variable {t : Table} {a b H q : ℕ}

theorem span_spec (w n : ℕ) :
    (spanSize w n).1 = (if 1 < w then min w n else 0) ∧
    (spanSize w n).2 ≤ 4 := by
  simp only [spanSize,branch,Cost.lt,Cost.le,ret,decide_eq_true_eq,min_def]
  split_ifs <;> simp

theorem calculate_cost (s : ℕ × Counts) : (calculate s).2 ≤ 29 := by
  let w := (width s).1
  let n := s.2.2.1-(s.2.1+(s.2.2.2.1-s.2.1)/w*w)
  have tm : (width s).2 = 5 := rfl
  have c := (span_spec w n).2
  simp only [calculate,inBlock,Cost.bind,Cost.sub,Cost.add,Cost.div,Cost.mul,ret,tm]
  unfold n w at c
  omega

theorem bounds_cost (t : Table) (a b H q : ℕ) :
    (bounds (t,a,b,H,q)).2 =
      ((lower t a).2 + ((lower t b).2 + ((lower t q).2 +
      (1+(lower t (q+1)).2+1)+1)+1)+1) := rfl

def priceInspect (h : ℕ) := 60+76*h

theorem Valid.inspect (a₀ : Valid t) (a b H q : ℕ) :
    let r := Ordered.inspect (t,a,b,H,q)
    r.1.1 = (t,a,b,H,q) ∧
    r.1.2 = (name t a b H q,start t a b H q,length t a b H q) ∧
    r.2 ≤ priceInspect (bits t) := by
  let k := thick t a b H
  let y := rank t b - start t a b H q
  refine ⟨rfl,?_,?_⟩
  · exact Prod.ext rfl (Prod.ext rfl (span_spec k y).1)
  · let p := (bounds (t,a,b,H,q)).1
    have cost := calculate_cost (p.1.2.2.2.1,p.2)
    have v := a₀.cost a
    have x := a₀.cost b
    have z := a₀.cost q
    have u := a₀.cost (q+1)
    simp only [Ordered.inspect,Cost.bind,ret,priceInspect,bounds_cost]
    unfold p at cost
    omega

end GMP.Queries.Ordered
