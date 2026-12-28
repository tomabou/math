import GMP.Time.Search.VEBWrite

/-!
# A stack of high digit decisions for predecessor search
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

abbrev Frame := ℕ × ℕ × ℕ
abbrev Answer := Register × ℕ

def there (z : Sparse × ℕ × ℕ) : Run Bool :=
  Cost.bind (Sparse.probe (z.1,z.2.1)) fun v =>
  Cost.bind (Cost.lt 0 v) fun nonempty =>
  Cost.bind (Cost.le v z.2.2) fun fits =>
  Cost.conj nonempty fits

def choose (z : Job) : Run (Frame × Job) :=
  let p := z.2.2.1
  let x := z.2.2.2
  Cost.bind (Cost.sub z.2.1 1) fun h =>
  Cost.bind (Cost.read z.1.1 h 0) fun b =>
  Cost.bind (Cost.div x b) fun i =>
  Cost.bind (Cost.mod x b) fun j =>
  Cost.bind (child (p,b,i)) fun q =>
  Cost.bind (Cost.add j 1) fun t =>
  branch (there (z.1.2,q,t))
    (fun _ => ret ((1,b,i),z.1,h,q,j))
    (fun _ =>
      Cost.bind (Cost.add p 2) fun u =>
      branch (there (z.1.2,u,i))
        (fun _ => Cost.bind (Cost.sub i 1) fun k => ret ((2,b,p),z.1,h,u,k))
        (fun _ =>
          Cost.bind (Sparse.probe (z.1.2,p)) fun l =>
          Cost.bind (Cost.sub l 1) fun y => ret ((0,y,0),z.1,0,0,0)))

def down (z : Job) : Run (Frame × Job) :=
  branch (Cost.eq z.2.2.1 0) (fun _ => ret ((0,0,0),z)) (fun _ => choose z)

def bottom (z : Job) : Run Answer :=
  Cost.bind (Cost.add z.2.2.1 1) fun p =>
  Cost.bind (Sparse.probe (z.1.2,p)) fun hi =>
  Cost.bind (Sparse.probe (z.1.2,z.2.2.1)) fun lo =>
  Cost.bind (Cost.add z.2.2.2 1) fun x =>
  branch (Cost.le hi x)
    (fun _ => Cost.bind (Cost.sub hi 1) fun y => ret (z.1,y))
    (fun _ => Cost.bind (Cost.sub lo 1) fun y => ret (z.1,y))

def raiseDigit (z : Frame × Answer) : Run Answer :=
  let b := z.1.2.1
  let v := z.1.2.2
  let r := z.2.1
  let x := z.2.2
  branch (Cost.eq z.1.1 0)
    (fun _ => ret (r,b))
    (fun _ => branch (Cost.eq z.1.1 1)
      (fun _ =>
        Cost.bind (Cost.mul b v) fun i =>
        Cost.bind (Cost.add i x) fun y => ret (r,y))
      (fun _ =>
        Cost.bind (child (v,b,x)) fun q =>
        Cost.bind (Cost.add q 1) fun j =>
        Cost.bind (Sparse.probe (r.2,j)) fun hi =>
        Cost.bind (Cost.sub hi 1) fun low =>
        Cost.bind (Cost.mul b x) fun i =>
        Cost.bind (Cost.add i low) fun y => ret (r,y)))

abbrev predCore := StackLoop.denote down bottom raiseDigit

def predecessor (z : Job) : Run Answer :=
  StackLoop.run down bottom raiseDigit (0,0,0) (z.2.1,z)

theorem there_expr : Expr Bit there := by certify_cost [Sparse.probe_checked (F:=Bit)]

theorem choose_checked : Checked Bit choose := by
  certify_cost [child_expr,there_expr,Sparse.probe_checked (F:=Bit)]

theorem down_checked : Checked Bit down := by certify_cost [choose_checked]
theorem bottom_checked : Checked Bit bottom := by certify_cost [Sparse.probe_checked (F:=Bit)]
theorem raiseDigit_checked : Checked Bit raiseDigit := by
  certify_cost [child_expr,Sparse.probe_checked (F:=Bit)]

theorem predecessor_checked : Checked Bit predecessor := by
  unfold predecessor
  have check := StackLoop.run_checked down bottom raiseDigit (0,0,0)
    (.pair .index (.pair .index .index)) down_checked bottom_checked raiseDigit_checked
  exact Checked.input (.comp (.save .index (.fst (.snd .arg))) .swap) check

end GMP.Search.VEB

