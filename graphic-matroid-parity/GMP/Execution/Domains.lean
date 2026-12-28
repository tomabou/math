import GMP.Execution.Code

/-!
# When no implicit default is needed

`Defined` checks the actual visits of a scalar execution. It asks for
nonzero divisors at each division and remainder, and for in-range
indices at every ordinary array read and write. A branch checks only
its selected arm. Neither the specification nor the algorithm needs
a bound on the word size.

An exchange already tests the index before either access. Reservation,
sparse query and sparse update are separate library calls. We can
apply the same check to their implementations on ordinary arrays.
-/

namespace GMP.Execution

variable {F X Y : Type}

def Index.allowed {Y : Type} : Index Y → ℕ → Prop
  | .div, y => y ≠ 0
  | .mod, y => y ≠ 0
  | _, _ => True

def Arithmetic.allowed [Zero F] : Arithmetic → F → Prop
  | .div, y => y ≠ 0
  | _, _ => True

namespace Domain

/-- Check exactly the states entered during the counted loop. -/
def rounds (run : ℕ × X → Log X) (ok : ℕ × X → Prop) : ℕ → ℕ → X → Prop
  | 0, _, _ => True
  | n+1, i, x => ok (i,x) ∧ rounds run ok n (i+1) (run (i,x)).1

/-- Stop immediately upon receiving the exit flag. -/
def early (run : ℕ × X → Log (X × Bool)) (ok : ℕ × X → Prop) : ℕ → ℕ → X → Prop
  | 0, _, _ => True
  | n+1, i, x =>
    let y := (run (i,x)).1
    ok (i,x) ∧ (if y.2 then True else early run ok n (i+1) y.1)

end Domain

variable [Field F] [DecidableEq F]

def ScalarTerm.Defined {X Y : Type} : ScalarTerm F X Y → X → Prop
  | .idx i _ b, x => i.allowed (b.run x)
  | .field i _ b, x => i.allowed (b.run x)
  | .read _ a i _, x => i.run x < (a.run x).size
  | .branch b p q, x =>
    b.Defined x ∧ (if (b.eval x).1 then p.Defined x else q.Defined x)
  | .bind p q, x => p.Defined x ∧ q.Defined (x,(p.eval x).1)
  | .input v p, x => p.Defined (v.run x)
  | _, _ => True

def Code.Defined {X Y : Type} : Code F X Y → X → Prop
  | .observe t, x => t.Defined x
  | .input v p, x => p.Defined (v.run x)
  | .output p _, x => p.Defined x
  | .frame p, x => p.Defined x.2
  | .branch b p q, x =>
    b.Defined x ∧ (if (b.eval x).1 then p.Defined x else q.Defined x)
  | .bind t p, x => t.Defined x ∧ p.Defined (x,(t.eval x).1)
  | .invoke _ v p q, x => p.Defined (v.run x) ∧ q.Defined (x,(p.eval (v.run x)).1)
  | .pipe p q, x => p.Defined x ∧ q.Defined (p.eval x).1
  | .update _ a i _, x => i.run x < (a.run x).2.size
  | .store _ a i _, x => i.run x < (a.run x).size
  | .loop n p, x => Domain.rounds p.eval p.Defined (n.run x) 0 x
  | .untilFlag n p, x => Domain.early p.eval p.Defined (n.run x) 0 x
  | _, _ => True

end GMP.Execution

