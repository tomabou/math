import GMP.Near.Catalog.Payload

/-!
# Invariants shared between the three search structures

One ledger is chosen after preprocessing. Its local potential
depends on the represented data alone. In particular changing a
global color, a reference, or an active bit is a payload operation.
-/

namespace GMP.Near.Catalog

open GMP.Cost GMP.Near.Bins GMP.Near.Aggregate GMP.Near.Short

structure Ledger (E T H : Type) where
  stored : Cuts → Snapshot E → T → Prop
  valid : Menu → Cuts → Snapshot E → H → Prop
  money : T → ℕ
  credit : H → ℕ
  fee : ℕ
  previous : ∀ c S T v, stored c S v → Changes S T → stored c T v
  later : ∀ U c S T v, valid U c S v → Changes S T → valid U c T v

variable {k : ℕ} {E D T H Q : Type} {p : Method k}

def Ledger.side (b : Ledger E T H) (U : Menu) (c : Cuts) (S : Snapshot E)
    (x : Q) : Side Q H where
  data := x
  valid := b.valid U c S
  bank := b.credit
  fee := b.fee
  peak := 0

def reserve (b : Ledger E T H) (r : Rates) (S : Snapshot E) (v : Resident p E T) :=
  memoryBank S r.inner v.2.2.1 + b.money v.2.2.2

def balance (b : Ledger E T H) (r : Rates) (S : Snapshot E) (v : Working p E H) :=
  Bins.balance S r.inner r.outer r.cache v.2.1 + b.credit v.2.2

structure Staged (p : Method k) (s : Source k) (N : Network) (z : Depot)
    (b : Ledger E T H) (S : Snapshot E) (c : Cuts) (v : Resident p E T) : Prop where
  base : v.1 = (s,(p.build s).1.2)
  graph : v.2.1 = N.g
  home : Bins.home v.2.2.1 = z
  ready : Primed (file z) S c v.2.2.1
  stored : b.stored c S v.2.2.2

structure Running (p : Method k) (s : Source k) (N : Network) (z : Depot)
    (b : Ledger E T H) (r : Rates) (S : Snapshot E) (U : Menu) (c : Cuts)
    (v : Working p E H) : Prop where
  base : v.1 = (s,(p.build s).1.2)
  data : Ordered U z c
  online : Online N data.rule S r.inner r.outer v.2.1
  valid : b.valid U c S v.2.2

end GMP.Near.Catalog
