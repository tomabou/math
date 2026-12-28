import GMP.Time.Search.MiniOperator

/-!
# Conjunction, disjunction, difference and parity of sensors
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

namespace Sensor

abbrev Pair (A B : Type) := State A × State B

variable {E A B : Type} {P : Allows E} {R S : Predicate E} {f : Gate}
  (p : Sensor E A P R) (q : Sensor E B P S) (o : Operator f)

def fresh2 (u : Unit) : Run (State (Pair A B)) :=
  Cost.bind (p.fresh u) fun a =>
  Cost.bind (Cost.frame q.fresh (a,())) fun b =>
  ret (b,0)

def add2 (z : Input E (Pair A B)) : Run (Kit × State (Pair A B)) :=
  Cost.bind (Cost.frame p.add ((z.1.2.1.2,z.2),(z.1.1,z.1.2.1.1),z.2)) fun u =>
  Cost.bind (Cost.frame q.add (u.2.2,(u.2.1,u.1.1),u.1.2)) fun v =>
  Cost.bind (o.applyOp (v.2.1,v.1.2,v.2.2.2)) fun m =>
  ret (v.2.1,(v.1,v.2.2),m)

theorem checked2 : Checked Bit (fresh2 p q) := by
  have m : Checked Bit (fun a : State A => Cost.frame q.fresh (a,())) :=
    .input (.save .unit (.lit .unit ())) (.frame q.checkedFresh)
  exact .pipe p.checkedFresh (.pipe m (.value (.save .index (.lit .index 0))))

theorem checkedStepAux (se : Scalar Bit E) : Checked Bit (add2 p q o) := by
  certify_cost [p.checkedAdd,q.checkedAdd,o.check]

theorem checkedStep2 : Checked Bit (add2 p q o) := checkedStepAux p q o p.scalar

def combine : Sensor E (Pair A B) P (fun x y => f (R x y) (S x y)) where
  scalar := p.scalar
  cell := .pair p.stateCell q.stateCell
  fresh := fresh2 p q
  add := add2 p q o
  checkedFresh := checked2 p q
  checkedAdd := checkedStep2 p q o
  price := p.price+q.price+23
  ok k n z b := p.ok k n z b.1.1 ∧ q.ok k n z b.1.2 ∧
    Represents k b.2 (relate (fun x y => f (R x y) (S x y)) n z)
  reads u := u.2.2
  init := by
    intro k hk z
    obtain ⟨a,b⟩ := p.init hk z
    obtain ⟨u,w⟩ := q.init hk z
    refine ⟨⟨a,u,(Represents.zero k).congr (by simp [relate])⟩,?_⟩
    simp only [fresh2,Cost.bind,Cost.frame,ret]
    omega
  step := by
    intro k n h t z b g current depth space e legal
    obtain ⟨a,i,ea,va,ca⟩ := p.step g current.1 depth space legal
    obtain ⟨d,j,ed,vd,cd⟩ := q.step g current.2.1 depth space legal
    let c := o.applyOp (t,a.2,d.2)
    refine ⟨((a,d),c.1),i+(j+(c.2+0+1)+1)+1,?_,⟨va,vd,o.relate g (p.reads va) (q.reads vd)⟩,?_⟩
    · simp only [add2,Cost.bind,Cost.frame,ea,ed,ret,c]
    have : c.2 ≤ 20 := o.cost _
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_succ 23]
    omega

end Sensor

end GMP.Search.Mini

