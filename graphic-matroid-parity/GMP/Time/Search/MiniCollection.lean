import GMP.Time.Search.MiniIncidence

/-!
# Several sensors on the same sequence of stable records
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Load (E A : Type) := (Kit × A) × ℕ × ℕ × E

structure Collection (E A : Type) (P : Allows E) where
  scalar : Scalar Bit E
  cell : Cell Bit A
  fresh : Unit → Run A
  add : Load E A → Run (Kit × A)
  checkedFresh : Checked Bit fresh
  checkedAdd : Checked Bit add
  price : ℕ
  ok : ℕ → ℕ → Entries E → A → Prop
  init : ∀ {k}, 0 < k → ∀ z, ok k 0 z (fresh ()).1 ∧ (fresh ()).2 ≤ price
  step : ∀ {k n h t z b}, Kit.Valid k t → ok k n z b → k ≤ 2^h → n+1 < k →
    ∀ {e}, P k e → ∃ b' d, add ((t,b),h,n,e) = ((t,b'),d) ∧
      ok k (n+1) (entered z n e) b' ∧ d ≤ price*(h+1)

variable {E A B : Type} {P : Allows E} {R : Predicate E}

def Sensor.collection (p : Sensor E A P R) : Collection E (State A) P :=
  ⟨p.scalar,p.stateCell,p.fresh,p.add,p.checkedFresh,p.checkedAdd,p.price,p.ok,p.init,p.step⟩

namespace Collection

variable (p : Collection E A P) (q : Collection E B P)

def new2 (u : Unit) : Run (A × B) :=
  Cost.bind (p.fresh u) fun a => Cost.frame q.fresh (a,())

def put2 (z : Load E (A × B)) : Run (Kit × A × B) :=
  Cost.bind (Cost.frame p.add ((z.1.2.2,z.2),(z.1.1,z.1.2.1),z.2)) fun u =>
  Cost.bind (Cost.frame q.add (u.2.2,(u.2.1,u.1.1),u.1.2)) fun v =>
  ret (v.2.1,v.1,v.2.2)

theorem new2_checked : Checked Bit (new2 p q) := by
  have m : Checked Bit (fun a : A => Cost.frame q.fresh (a,())) :=
    .input (.save .unit (.lit .unit ())) (.frame q.checkedFresh)
  exact .pipe p.checkedFresh m

theorem put2_checked (se : Scalar Bit E) : Checked Bit (put2 p q) := by
  certify_cost [p.checkedAdd,q.checkedAdd]

def pair : Collection E (A × B) P where
  scalar := p.scalar
  cell := .pair p.cell q.cell
  fresh := new2 p q
  add := put2 p q
  checkedFresh := new2_checked p q
  checkedAdd := put2_checked p q p.scalar
  price := p.price+q.price+2
  ok k n z b := p.ok k n z b.1 ∧ q.ok k n z b.2
  init := by
    intro k hk z
    obtain ⟨a,b⟩ := p.init hk z
    obtain ⟨u,w⟩ := q.init hk z
    refine ⟨⟨a,u⟩,?_⟩
    simp only [new2,Cost.bind,Cost.frame]
    omega
  step := by
    intro k n h t z b g current depth space e legal
    obtain ⟨a,i,ea,va,ca⟩ := p.step g current.1 depth space legal
    obtain ⟨d,j,ed,vd,cd⟩ := q.step g current.2 depth space legal
    refine ⟨(a,d),i+(j+0+1)+1,?_,⟨va,vd⟩,?_⟩
    · simp only [put2,Cost.bind,Cost.frame,ea,ed,ret]
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_succ 2]
    omega

end Collection

end GMP.Search.Mini

