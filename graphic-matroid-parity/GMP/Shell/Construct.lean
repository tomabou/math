import GMP.Shell.Layout

/-!
# Constructing a single record by scalar operations
-/

namespace GMP.Shell.Layout

open GMP.Cost GMP.Reduction.ArrayCode

def isOdd (p : Position) :=
  Cost.bind (Cost.mod p.level 2) fun r =>
  branch (ret p.side) (fun _ => Cost.eq r 0) (fun _ => Cost.eq r 1)

def orient (kind x u y v H j g : ℕ) : Run Meta :=
  branch (Cost.le v u)
    (fun _ => ret (kind,v,x,y,H,j,g,true))
    (fun _ => ret (kind,u,y,x,H,j,g,false))

def emit (n ℓ H j x kind offset : ℕ) (b : Position) :=
  Cost.bind (Cost.sub ℓ b.level) fun p =>
  Cost.bind (Cost.add p j) fun f =>
  Cost.bind (Cost.add ℓ 1) fun sum =>
  Cost.bind (Cost.sub sum f) fun entry =>
  Cost.bind (branch (Cost.eq j 1) (fun _ => ret H) (fun _ => ret 0)) fun entrance =>
  Cost.bind (Cost.sub j 1) fun i =>
  Cost.bind (Cost.add offset i) fun k =>
  Cost.bind (Cost.add n k) fun r =>
  Cost.bind (Cost.mul 2 r) fun g =>
  orient kind entrance entry x f H j g

def guarded (n ℓ H j x kind offset : ℕ) (b : Position) :=
  branch (isOdd b)
    (fun _ => emit n ℓ H j x kind offset b)
    (fun _ => ret Meta.blank)

def directAt (a : Table) (twice r : ℕ) (p : Position) :=
  branch (Cost.le r twice) (fun _ =>
    Cost.bind (Cost.mod r 2) fun parity =>
    branch (Cost.eq parity 1) (fun _ =>
      branch (isOdd p) (fun _ =>
        Cost.bind (Cost.add r 1) fun i =>
        Cost.bind (Cost.read a i Position.blank) fun q =>
        orient 1 r p.level i q.level 0 0 0)
        (fun _ => ret Meta.blank))
      (fun _ => ret Meta.blank))
    (fun _ => ret Meta.blank)

def unitAt (a : Table) (t : Array ℕ) (n ℓ r : ℕ) (p : Position) :=
  branch (ret p.scanned) (fun _ =>
    Cost.bind (Cost.read a p.shell Position.blank) fun b =>
    Cost.bind (Cost.sub ℓ b.level) fun tip =>
    Cost.bind (Cost.sub p.level tip) fun j =>
    branch (Cost.eq j 0) (fun _ => ret Meta.blank) (fun _ =>
      Cost.bind (Cost.read t p.shell 0) fun o =>
      guarded n ℓ p.shell j r 3 o b))
    (fun _ => ret Meta.blank)

def mainAt (a : Table) (t : Array ℕ) (n twice ℓ r : ℕ) :=
  branch (Cost.eq r 0) (fun _ => ret Meta.blank) (fun _ =>
    Cost.bind (Cost.read a r Position.blank) fun p =>
    branch (ret p.source) (fun _ => ret (source r)) (fun _ =>
      branch (Cost.eq p.shell 0)
        (fun _ => directAt a twice r p)
        (fun _ => unitAt a t n ℓ r p)))

def zeroAt (a : Table) (t : Array ℕ) (n ℓ H j o : ℕ) :=
  branch (Cost.eq H 0) (fun _ => ret Meta.blank) (fun _ =>
    Cost.bind (Cost.read t H 0) fun lim =>
    branch (Cost.le j lim)
      (fun _ => Cost.bind (Cost.read a H Position.blank) fun b => guarded n ℓ H j 0 4 o b)
      (fun _ => ret Meta.blank))

theorem odd_spec (p : Position) :
    ((isOdd p).1 = true ↔ odd p) ∧ (isOdd p).2 = 4 := by
  cases eq : p.side <;> simp [isOdd,Cost.bind,Cost.mod,Cost.eq,branch,ret,eq,odd]
  all_goals exact decide_eq_true_iff

theorem orient_eq (kind x u y v H j g : ℕ) :
    orient kind x u y v H j g = (ordered kind x u y v H j g,2) := by
  by_cases lt : v ≤ u <;> simp [orient,Cost.le,branch,ret,ordered,lt]

theorem emit_eq (a : Table) (m ℓ H j x kind : ℕ) :
    emit a.size ℓ H j x kind (base a m H) (atName a H) =
      (shellRecord a m ℓ H j x kind,21) := by
  by_cases firstStep : j = 1 <;>
    simp [emit,Cost.bind,Cost.sub,Cost.add,Cost.mul,Cost.eq,branch,ret,orient_eq,
      firstStep,shellRecord,height,Meta.firstId,first]

theorem guarded_spec (a : Table) (m ℓ H j x kind : ℕ) :
    let z := guarded a.size ℓ H j x kind (base a m H) (atName a H)
    z.1 = (if odd (atName a H) then shellRecord a m ℓ H j x kind else Meta.blank) ∧
    z.2 ≤ 26 := by
  by_cases hit : odd (atName a H) <;>
    simp [guarded,branch,(odd_spec _).1,(odd_spec _).2,hit,emit_eq,ret]

theorem directAt_spec (a : Table) (m r : ℕ) :
    let z := directAt a (2*m) r (atName a r)
    z.1 = (if r ≤ 2*m ∧ r%2 = 1 ∧ odd (atName a r) then direct a r else Meta.blank) ∧
    z.2 ≤ 17 := by
  by_cases hit : odd (atName a r) <;> by_cases bound : r ≤ 2*m <;>
    by_cases side : r%2 = 1 <;>
    simp [directAt,branch,Cost.bind,Cost.le,Cost.mod,Cost.eq,Cost.add,Cost.read,ret,
      orient_eq,(odd_spec _).1,(odd_spec _).2,hit,bound,side,direct]
  rfl

end GMP.Shell.Layout
