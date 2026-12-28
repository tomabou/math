import GMP.Queries.Epoch.Calendar
import GMP.Queries.Stack.Advance
import GMP.Queries.Leaf.Device

/-!
# Tariffs associated with the charged nested device

These are exactly the right hand sides of the local cost theorems.
Only the per-row reserve varies as a function of the date.
-/

namespace GMP.Queries.Epoch

open Stack

structure Ledger where
  width : ℕ
  bill : ℕ → Bill
  step : ℕ → Fee

def Ledger.cash (p : Ledger) := (p.bill 0).wake.each + (p.bill 0).retire.each
def Ledger.base (p : Ledger) := (p.bill 0).wake.fixed + (p.bill 0).retire.fixed
def Ledger.total (p : Ledger) (T : ℕ) := ∑ i ∈ Finset.range T, (p.step i).fixed
def Ledger.fund (p : Ledger) (W t : ℕ) := tickets W p.width t * p.cash

structure Regular (p : Ledger) : Prop where
  positive : 0 < p.width
  wake : ∀ t, (p.bill t).wake = (p.bill 0).wake
  retire : ∀ t, (p.bill t).retire = (p.bill 0).retire
  fee : ∀ t, (p.step t).each = pulse p.width t * p.cash
  base : ∀ t, pulse p.width t * p.base ≤ (p.step t).fixed

def leaf (M i c r shift : ℕ) : Ledger :=
  ⟨1,fun _ => Leaf.bill M i c r,fun _ =>
      replacement (Leaf.scanFee c r) (Leaf.scanFee c r) shift⟩

theorem leaf_regular (M i c r shift : ℕ) : Regular (leaf M i c r shift) := by
  refine ⟨Nat.zero_lt_one,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro t
    simp only [leaf,pulse,one_dvd,ite_true,Nat.one_mul,Ledger.cash,Leaf.bill,replacement]
  · intro t
    simp only [leaf,pulse,one_dvd,ite_true,Nat.one_mul,Ledger.base,Leaf.bill,replacement]
    omega

structure Design where
  E : Bridge.Config
  width : ℕ
  branch : ℕ
  a : ℕ
  d : ℕ
  rate : ℕ
  header : ℕ
  supply : Fee
  inspect : ℕ
  factor : ℕ
  unit : ℕ
  cuts : ℕ
  count : ℕ
  shift : ℕ
  boundary : ℕ

def Design.terms (D : Design) (p : Ledger) (t : ℕ) : Terms :=
  ⟨D.header,D.supply,D.inspect,D.branch,D.factor,D.unit,p.fund D.width t⟩

def Design.price (D : Design) (p : Ledger) (t : ℕ) :=
  costs D.E D.a D.d D.rate (D.terms p t) (p.bill t)

def Design.move (D : Design) (p : Ledger) (t : ℕ) :=
  if D.width ∣ t+1 then
    (replacement (D.price p t).retire (D.price p (t+1)).wake D.shift).plus (D.boundary+2)
  else
    (nextFee D.E.h D.cuts D.count (D.E.limit D.a) (p.step t)).plus (D.boundary+2)

def Design.layer (D : Design) (p : Ledger) : Ledger := ⟨D.width,D.price p,D.move p⟩

variable {p : Ledger} {D : Design}

theorem Regular.funded (r : Regular p) (n : Nested D.branch D.width p.width) (t : ℕ) :
    (p.bill t).retire.each ≤ p.fund D.width t := by
  rw [r.retire]
  exact (Nat.le_add_left _ _).trans (Anchor.scaled (n.positive t) p.cash)

theorem Regular.spend (r : Regular p) (n : Nested D.branch D.width p.width)
    {t : ℕ} (e : ¬ D.width ∣ t+1) :
    p.fund D.width (t+1)+(p.step t).each = p.fund D.width t := by
  rw [Ledger.fund,Ledger.fund,r.fee,← Nat.add_mul,n.spend e]

end GMP.Queries.Epoch
