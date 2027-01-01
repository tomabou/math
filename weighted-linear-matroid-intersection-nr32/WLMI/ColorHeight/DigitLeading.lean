import WLMI.ColorHeight.DigitCarry

/-! # The compiled dense leading-digit solver and its actual publication -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open History BodyHeight Model LV Layer
open Twin (tree vec same Link)
open WeightBits (Ext)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k q w n r N l t h a b : ℕ} {s : WeightBits.State q}

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

abbrev colors (n : ℕ) := vec (Fin n) (same (A:=Bool))
abbrev family (C : Machine K) (n : ℕ) := vec (Fin n) (vec (Flag.Color (Fin n)) C.link)
abbrev ask (C : Machine K) (n : ℕ) :=
  Twin.pair (family C n) (Twin.pair (grid n) (Twin.pair (colors n) (same (A:=ℝ))))

theorem leading (L : Laws C) (B : Pull C) (D : Ledger C k q w)
    (M : MM.Shapes) (P : MM.Square) (hn : 0 < n) (j l : ℕ) :
    JetBound C k q w (signed C n (n+n)) (stage C n (n+n)) AnyInput Active
      (Flag.leadingJet M P hn j l) := by
  refine ⟨Twin.Proofs.WLMI.Flag.leadingJet C.link M P hn j l,?_⟩
  intro s x u hx ok
  exact (all L B D (Rapid.device hn (Nat.le_add_right n n) l)
    (Twin.Proofs.WLMI.Rapid.device C.link hn (Nat.le_add_right n n) l)
    M P hn (Nat.le_add_right n n) j).bounded s x u hx ok

theorem split (L : Laws C) (B : Pull C) (D : Ledger C k q w)
    (M : MM.Shapes) (P : MM.Square) (hn : 0 < n) (i l j : ℕ)
    (x : Flag.Ask K n) (u : (Flag.leadingJet (K:=K) M P hn i l).Space)
    (hk : k ≤ b) (hi : i ≤ b) (hj : j ≤ b)
    (ok : Good C k (signed C n (n+n)) (Flag.leadingJet M P hn i l)
      (Flag.send i (x.1,x.2.1,x.2.2.2)) u)
    (ht : cost q w ((Flag.leadingJet M P hn i l).run (Flag.send i (x.1,x.2.1,x.2.2.2)) u).2 ≤ b) :
    Good C b (ask C n) (Flag.digitSplit M P hn i l j) x u := by
  apply JetBound.publication L (Flag.digitInput i) (Twin.Proofs.WLMI.Flag.digitInput C.link i)
    (Flag.publishCode j) (leading L B D M P hn i l) x u trivial hk (L.digit_input i hi) ok
  intro s hs hz
  exact L.publication j hj (ledger_price hs hz.current.right ht)

end WLMI.ThreadBits.Digits
