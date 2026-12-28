import GMP.Near.Engine.Ops

/-!
# Internal potential of a catalog

The bank of the application is excluded from this credit. A change
to the external store therefore requires no transfer of funds.
-/

namespace GMP.Near.Engine

open GMP.Near.Catalog
open GMP.Near.Bins (Snapshot Rates)
open GMP.Near.Short (Menu)

variable {E D T H : Type} {k : ℕ} {p : Method k}

def frozenCredit (b : Ledger E T H) (r : Rates) (v : Frozen p T) :=
  r.inner*Prefix.total v.2.2.1.2 + b.money v.2.2.2

def liveCredit (b : Ledger E T H) (r : Rates) (v : Live p H) :=
  let z := v.2.1.2.1
  r.inner*Prefix.total z.1.2.2 + r.outer*Prefix.total z.2 +
    r.cache*(3*Union.credit v.2.1.2.2) + b.credit v.2.2

theorem reserve_eq (b : Ledger E T H) (r : Rates) (S : Snapshot E) (v : Resident p E T) :
    reserve b r S v = S.bank (out v).2 + frozenCredit b r (out v).1 := by
  simp only [reserve,Bins.memoryBank,frozenCredit,out,frozen,Nat.add_assoc]

theorem balance_eq (b : Ledger E T H) (r : Rates) (S : Snapshot E) (v : Working p E H) :
    balance b r S v = S.bank (get v).2 + liveCredit b r (get v).1 := by
  simp only [balance,Bins.balance,Bins.backendBank,liveCredit,Catalog.get,live,Aggregate.change,
    Bins.payload,Nat.add_assoc]

theorem reserve_put (b : Ledger E T H) (r : Rates) (S : Snapshot E) (v : Frozen p T) (e : E) :
    reserve b r S (put (v,e)) = S.bank e + frozenCredit b r v := reserve_eq _ _ _ _

theorem balance_set (b : Ledger E T H) (r : Rates) (S : Snapshot E) (v : Live p H) (e : E) :
    balance b r S (set (v,e)) = S.bank e + liveCredit b r v := balance_eq _ _ _ _

private theorem cancel {x a b c d : ℕ} (h : x+(a+b) ≤ a+c+d) : x+b ≤ c+d := by omega

theorem setup_charge {b : Ledger E T H} {r : Rates} {S : Snapshot E} {v : Resident p E T}
    {e : E} {x a d : ℕ} (eq : (out v).2 = e)
    (paid : x + reserve b r S v ≤ S.bank e + a + d + 1) :
    x + frozenCredit b r (out v).1 ≤ a+d+1 := by
  rw [reserve_eq,eq] at paid
  omega

theorem start_charge {b : Ledger E T H} {r : Rates} {S : Snapshot E}
    {v : Frozen p T} {e : E} {w : Working p E H} {x d : ℕ} (eq : (get w).2 = e)
    (paid : x + balance b r S w ≤ reserve b r S (put (v,e))+d) :
    x + liveCredit b r (get w).1 ≤ frozenCredit b r v + d := by
  rw [balance_eq,eq,reserve_put] at paid
  exact cancel paid

theorem probe_charge {b : Ledger E T H} {r : Rates} {S : Snapshot E}
    {v : Live p H} {e : E} {w : Working p E H} {x d : ℕ} (eq : (get w).2 = e)
    (paid : x + balance b r S w ≤ balance b r S (set (v,e))+d) :
    x + liveCredit b r (get w).1 ≤ liveCredit b r v + d := by
  rw [balance_eq,eq,balance_set] at paid
  exact cancel paid

theorem stop_charge {b : Ledger E T H} {r : Rates} {S : Snapshot E}
    {v : Live p H} {e : E} {w : Resident p E T} {x d : ℕ} (eq : (out w).2 = e)
    (paid : x + reserve b r S w ≤ balance b r S (set (v,e))+d) :
    x + frozenCredit b r (out w).1 ≤ liveCredit b r v + d := by
  rw [reserve_eq,eq,balance_set] at paid
  exact cancel paid

end GMP.Near.Engine

/-!
# The external parameters of the near structure

The logical batch descriptor is used only for correctness and
analysis. The programs read the source and the rank arrays themselves.
-/

namespace GMP.Near.Engine

open GMP.Near.Bins (Snapshot)
open GMP.Near.Short (Menu Columns)
open GMP.Near.Pure (Values)

structure Batch (k : ℕ) where
  s : Source k
  r : Aggregate.Axes
  level : ℕ
  cuts : ℕ
  extra : ℕ

variable {E : Type} {k : ℕ}

namespace Batch

variable (x : Batch k)

def n := x.s.1.1
def b := Time.size x.n x.level
def height := Time.levels x.n x.level
def tiny := decide (x.b^10000 ≤ Time.width x.n)
def amount := Scale.batch x.s x.r x.b
def epoch (A : ℕ) := A*x.amount/x.b
def fee (A : ℕ) := A*Near.width x.n
def allowance (A d : ℕ) := if x.tiny then A else A*x.height^d

theorem pos : 0 < x.b := Nat.succ_pos _

end Batch

structure Fits (x : Batch k) (c d : ℕ) : Prop where
  ready : Near.Ready x.s
  axes : Aggregate.Admissible x.s x.r
  scale : Scale.Parameters x.s x.b
  positive : 0 < x.n
  parts : x.r.2.2 = x.b^20
  ranks : x.r.2.1 ≤ (2*x.n)^c
  room : x.cuts ≤ c*x.b
  query : x.extra ≤ c*x.height^d

structure Phase (x : Batch k) (a : Ports E) (c : ℕ)
    (S : Snapshot E) (V U : Menu) (v : Values) (B P : ℕ) : Prop where
  reads : Pure.Reads x.s U S a.pick B
  tests : Pure.Tests x.s U S a.gate P
  coherent : Pure.Compatible x.s x.r U
  next : Pure.Advances x.s V U
  slots : U.width ≤ x.cuts
  copies : U.copies ≤ c*x.b^17
  pick : B ≤ c*x.b
  gate : P+1 ≤ c*x.b
  coordinates : x.tiny = false → Pure.Coordinates x.s x.r a.filter S v x.extra

structure Question (f rev : Bool) (x : Batch k) (a : Ports E)
    (S : Snapshot E) (U : Menu) (v : Values) (e : E)
    (q : Near.Row k) (j : Aggregate.Choice) (cols : Columns) (P : ℕ → Prop) : Prop where
  names : Pure.Names x.s S a.read
  legal : Near.Legal x.n x.s.1.2.1 q
  matchTest : Short.Matches f x.s q x.r.1 U S j P
  exact : Short.Exact f x.s q x.r.1 rev cols
  coordinates : x.tiny = false → Pure.Coordinates x.s x.r a.filter S v x.extra
  test : x.tiny = false → Pure.Probe x.s x.r a.filter v U q j rev cols e x.extra S

end GMP.Near.Engine
