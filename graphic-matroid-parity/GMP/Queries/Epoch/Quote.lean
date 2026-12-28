import GMP.Queries.Epoch.Total
import GMP.Queries.Supply.Open

/-!
# A common scale for a finite stack

B pays for the fixed work, T bounds the number of dates, A
bounds the ratio of neighboring widths. The row rate for
mutations includes A. The rate for an opening, a query or a
closing does not. All powers of the width h are kept separate.
-/

namespace GMP.Queries.Epoch

open Stack

structure Compact (p : Ledger) (B A T y : ℕ) : Prop extends Regular p where
  start : ∀ i, (p.bill i).reserve ≤ B*y
  load : p.cash ≤ y
  touch : ∀ i, (p.bill i).update ≤ A*y
  ask : ∀ i, (p.bill i).ask ≤ y
  all : p.total T ≤ B*y

/-- Rates of scalar routines. Here a,d,k are input-independent. -/
structure Quote where
  a : ℕ
  d : ℕ
  k : ℕ
  rate : ℕ → ℕ
  pay : ℕ → ℕ

/-- Capacities and numbers of cuts. Neither name counts nor
    numbers of cuts are assigned unit cost. -/
structure Layout where
  E : Bridge.Config
  A : ℕ
  W : ℕ
  now : ℕ
  old : ℕ

namespace Quote

def unit (q : Quote) (h y : ℕ) :=
  Bridge.debit q.a (q.rate h) y y+9

def design (q : Quote) (l : Layout) (y : ℕ) : Design :=
  let h := l.E.h
  let c := q.pay h
  ⟨l.E,l.W,l.A,q.a,q.d,q.rate h,c,
    Supply.fee (Supply.amount h ((l.old+1)*c) l.old) c,
    c,q.k,q.unit h y,(l.now+1)*c,l.now,c,c⟩

def wake (q : Quote) (h y : ℕ) :=
  Anchor.wakePrice q.a q.d h (q.rate h) q.k (q.unit h y)

def storage (q : Quote) (h y : ℕ) :=
  q.pay h+7+y+(2*(q.rate h+3)+q.a*(22+17+11)+26+14+14+10)+3

def cash (q : Quote) (h y : ℕ) :=
  (4+q.pay h+8)+q.wake h y+Bridge.closeRate q.a (q.rate h)

def change (q : Quote) (h y : ℕ) := q.unit h y+13

def query (q : Quote) (h y : ℕ) :=
  Bridge.queryCost q.a (q.rate h) (q.pay h) y

def daily (q : Quote) (h : ℕ) :=
  q.pay h+2+(Anchor.cutPrice h+4)+q.pay h+3

def periodic (q : Quote) (h y : ℕ) :=
  q.pay h+2+Ordered.cost h 6+4+q.wake h y+1+q.pay h+5

def span (q : Quote) (h y : ℕ) :=
  q.daily h+q.periodic h y+y+2^q.a*y

def ceiling (q : Quote) (h y : ℕ) :=
  q.storage h y+q.cash h y+q.change h y+q.query h y+q.span h y

def bottom (q : Quote) (h : ℕ) :=
  let c := q.pay h
  let r := q.rate h
  (c+2*r+1)+2*(4+(c+r+1)+3)+(c+r+1+22)+(r+8)+(1+1+c+2)

end Quote

/-- The width and size conditions needed from a single layer.
    The terms in `now`, `old` and `copies` account for every opening. -/
structure Fits (q : Quote) (l : Layout) (p : Ledger) (B T : ℕ) : Prop where
  nested : Nested l.A l.W p.width
  horizon : l.W ≤ T
  room : l.E.capacity q.a ≤ B
  now : T*(l.now+1) ≤ B
  old : (T/l.W)*(l.old+1) ≤ B
  copies : (T/p.width)*(l.E.N*l.E.F) ≤ B

end GMP.Queries.Epoch
