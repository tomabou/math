import WLMI.ColorHeight.GuardShared
import WLMI.ColorHeight.DigitBodies
import WLMI.ThreadBits.Origin

/-! # Concrete dense digit calls with no hypotheses on the tapes or on intermediate matrices -/
noncomputable section
namespace WLMI.ThreadBits.Digits.Normal
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Layer Model LV
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {r n k b i l q w : ℕ} {O : Origin K l r}
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def bill (M : MM.Shapes) (S : MM.Square) (n l j : ℕ) :=
  sharedClock n (n+n) (normalization S n) (RapidTime.bill M (n+n) n l) j

theorem dense (L : Laws C) (P : Pull C) (D : Ledger C k q w) (H : Roots C O i)
    (M : MM.Shapes) (S : MM.Square) (R : Flag.Policy) (hn : 0 < n) (j : ℕ)
    (hp : RapidChecks.Ready C (Rapid.device hn (Nat.le_add_right n n) l) M
      (PivotBits.budget C.g n (heightAt C O i)) (RapidChecks.count n (n+n)) k)
    (hs : fee C S n ≤ k) (hk : k ≤ b) (hj : j ≤ b) (hr : R.margin ≤ b)
    (hd : n+n ≤ 2^i) (ht : cost q w (bill M S n l j) ≤ b) :
    SolvedDense C O b i (Flag.digits M S R hn j l) := by
  apply dense_core L P D M S R hn j hk hj hr hd ht
  intro x hx ξ
  have ha : Table C.g (Matrix.of (Flag.front x.2.1)) (heightAt C O i) :=
    (H.dense hx.2).table.select Flag.untag
  exact shared L hp (RapidTime.clock M hn (Nat.le_add_right n n) l)
    S hn (Nat.le_add_right n n) hs (Flag.send j (x.2.1,x.2.2.1,x.2.2.2.2))
    ha (UnitColumns.partition K n) ξ j

end WLMI.ThreadBits.Digits.Normal
