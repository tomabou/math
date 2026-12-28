import GMP.Queries.Anchor.History

/-!
# Reading a digit of an end address

Both tables are returned. Computing the contribution from earlier
thresholds costs two predecessor queries. All further operations
are on indices.
-/

namespace GMP.Queries.Anchor

open GMP.Cost Keys
open Ordered (Valid Table bits rank name)

abbrev Argument := ℕ × ℕ × ℕ × ℕ

def tally (p : Table × ℕ × ℕ) : Run (Table × ℕ) :=
  Cost.bind (Cost.add p.2.2 1) fun q =>
  Cost.bind (frame Ordered.find (p.2.1,p.1,q)) fun r =>
  Cost.bind (frame Ordered.find (r.2.2,r.2.1.1,r.1)) fun w =>
  Cost.bind (Cost.sub w.1 w.2.2) fun v =>
  ret (w.2.1.1,v)

def request (s : Argument × ℕ) :=
  Cost.bind (Cost.mul s.1.2.2.1 s.1.1) fun a =>
  Cost.bind (Cost.add s.1.2.2.1 1) fun j =>
  Cost.bind (Cost.mul j s.1.1) fun b =>
  Cost.bind (Cost.add a s.2) fun q =>
  ret (a,b,s.1.2.1,q)

def readDigit (s : Directory × Argument × ℕ) : Run (Directory × ℕ) :=
  Cost.bind (request s.2) fun x =>
  Cost.bind (frame Ordered.inspect (s.1.2,s.1.1,x)) fun r =>
  Cost.bind (frame tally ((r.2.1.1,r.2.2.1),r.1,r.2.1.2.1,r.2.1.2.2.2.2)) fun w =>
  Cost.bind (Cost.add w.1.2 w.2.2) fun v =>
  ret ((w.1.1,w.2.1),v)

theorem tally_checked : Checked Bit tally := by certify_cost [Ordered.find_checked]

theorem request_expr : Expr Bit request := by certify_cost

theorem readDigit_checked : Checked Bit readDigit := by
  certify_cost [Ordered.inspect_checked,request_expr,tally_checked]

variable {t : Table} {p : Directory} {h h' : ℕ}

theorem tally_spec (v : Valid t) (a q : ℕ) :
    let s := tally (t,a,q)
    s.1 = (t,previous t a q) ∧ s.2 ≤ 14+bits t*38 := by
  refine ⟨rfl,?_⟩
  have l := v.cost a
  have m := v.cost (q+1)
  change 1+((Ordered.lower t (q+1)).2+((Ordered.lower t a).2+(1+0+1)+1)+1)+1 ≤ _
  omega

def digitCost (h h' : ℕ) := 31+Ordered.priceInspect h + 14+h'*38

theorem readDigit_spec (a : Valid p.1) (b : Valid p.2) (L H c R x : ℕ) :
    let s := readDigit (p,(L,H,c,R),x)
    s.1 = (p,digit p L H c x) ∧ s.2 ≤ digitCost (bits p.1) (bits p.2) := by
  obtain ⟨e,v,time⟩ := a.inspect (low L c) (high L c) H (low L c+x)
  obtain ⟨e',time'⟩ := tally_spec b (low L c) (low L c+x)
  have q : request ((L,H,c,R),x) = ((low L c,high L c,H,low L c+x),8) := rfl
  simp only [readDigit,q,frame,Cost.bind,e,v,e',Cost.add,ret,digitCost]
  exact ⟨rfl,by omega⟩

end GMP.Queries.Anchor
