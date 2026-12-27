import WLMI.ColorHeight.DigitInside

/-! # Exactly one solver premise for the repeated sparse digit calls -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open History Height Height.Flow Model LV
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k q w n r l b t d fee err : ℕ} {O : Origin K l r}
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem warm_core (L : Laws C) (B : Pull C) (D : Ledger C k q w)
    (E : Copanel.Engine K n r l fee err) (eE : Twin.Records.WLMI.Copanel.Engine C.link E E)
    (i j : ℕ) (hk : k ≤ b) (hi : i ≤ b) (hj : j ≤ b) (hd : n+n ≤ 2^d)
    (ht : cost q w (span n t i) ≤ b)
    (h : ∀ A : Skin.Pack K n r, O.wide A →
      ∀ y z, Clocked C k t (warm C n r) E.jet (A,y,z)) :
    SolvedWide C O b d (Copanel.publish E (Copanel.giveCode j) i) := by
  apply warm_solved L B D E eE i j hk hi hj hd
  intro x hx
  exact (warm_clock E eE L B D i _ (h x.2.1 hx.2)).ready ht

theorem far_core (L : Laws C) (B : Pull C) (D : Ledger C k q w)
    (E : Far.Refiner K n r l fee err) (eE : Twin.Records.WLMI.Far.Refiner C.link E E)
    (i j : ℕ) (hk : k ≤ b) (hi : i ≤ b) (hj : j ≤ b) (hd : n+n ≤ 2^d)
    (ht : cost q w (span n t i) ≤ b)
    (h : ∀ A : Skin.Pack K n r, O.wide A →
      ∀ y z, Clocked C k t (far_request C n r l) E.jet (O.s,A,y,z)) :
    SolvedWide C O b d (Far.publish E i j) := by
  apply far_solved L B D E eE i j hk hi hj hd
  intro x hx
  apply Clocked.ready _ ht
  apply far_clock E eE L B D
  rw [hx.1]
  exact h x.2.1 hx.2

end WLMI.ThreadBits.Digits
