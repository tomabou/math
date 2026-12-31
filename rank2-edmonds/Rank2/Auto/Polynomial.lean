import Rank2.Internal.PowerF
import Rank2.OnlineLocal.Range
import Rank2.Online.Ops
import Rank2.Auto.Choice
import Rank2.Online.Tab
import Rank2.Online.Base

/-! Constant-degree formulas. For a product we enumerate exactly the
pairs contributing to the requested coefficient. Recurrences use no
arithmetic on polynomials as a primitive instruction. -/
set_option autoImplicit false
namespace Rank2.Online
open Internal
variable {A : Wire} {c a n : ℕ}

@[macro_inline] def EC.sumRange {f : Fin n → Code A Scalar} (e : ∀ i, EC (f i) c a)
    (hc : a+1 ≤ c) : EC (Code.sumList f (List.finRange n)) c 0 :=
  OnlineLocal.rangeLoop n (P:=fun l => EC (Code.sumList f l) c 0)
    (fun _ => by rw [Code.sumList];exact EC.lit false (by omega))
    (fun i _ ih => by rw [Code.sumList];exact (e i).add (ih ()) (by omega))

structure EP (p : PowerF A) where
  get : ∀ i, EC (p.coefficient i) 256 64

namespace EP
variable {p q : PowerF A}

@[macro_inline] def fixed {r : Code A Scalar} (e : EC r 256 a)
    (ha : a+1 ≤ 64 := by decide) : EP (.fixed r) where
  get i := by
    rw [PowerF.coefficient]
    exact (EC.branchI (fun _ => e) (fun _ => EC.lit false)).up (by omega)

@[macro_inline] def variableX : EP (.variableX (A:=A)) where
  get i := by
    rw [PowerF.coefficient]
    exact (EC.lit (decide (i = 1))).up (by decide)

@[macro_inline] def add (e : EP p) (f : EP q) : EP (.add p q) where
  get i := by
    rw [PowerF.coefficient]
    exact ((e.get i).add (f.get i)).up (by decide)

@[macro_inline] def sub (e : EP p) (f : EP q) : EP (.sub p q) where
  get i := by
    rw [PowerF.coefficient]
    exact ((e.get i).sub (f.get i)).up (by decide)

@[macro_inline] def mul (e : EP p) (f : EP q) : EP (.mul p q) where
  get i := by
    rw [PowerF.coefficient]
    exact (EC.sumRange
      (fun j => (e.get j.val).mul (f.get (i-j.val))) (by decide)).up (by decide)

@[macro_inline] def vector (e : EP p) (n : ℕ) (hc : 256 ≤ c) :
    EC (p.vector n) c 8 :=
  (EC.tab (I:=Fin n) (fun i => (e.get i.val).mono hc le_rfl)
    (by have h : Listing.fee (Fin n) = 1 := rfl;omega)).up
    (by apply of_decide_eq_true; rfl)

end EP
end Rank2.Online
