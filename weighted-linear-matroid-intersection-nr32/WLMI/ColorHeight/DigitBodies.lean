import WLMI.ColorHeight.DigitShared
import WLMI.ColorHeight.DigitCore

/-! # The dense compiler call from its actual refinement and normalization stages -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open History Height Height.Flow Model LV Layer
open Twin (tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k q w n r l N t h a b j m d : ℕ} {O : Origin K l r}
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def normalization (S : MM.Square) (n : ℕ) :=
  Normalize.time (Gauss.stretch (a:=2) (d:=1) S (2*(n+n))) (n+n) n

theorem leading_clock (L : Laws C)
    (M : MM.Shapes) (S : MM.Square) (hn : 0 < n) (i l : ℕ)
    (x : Signed K n (n+n))
    (h : ∀ ξ, Shared C k t (Rapid.device hn (Nat.le_add_right n n) l) M
      (Layer.method S hn (Nat.le_add_right n n)) i x ξ) :
    Clocked C k (sharedClock n (n+n) (normalization S n) t i)
      (signed C n (n+n)) (Flag.leadingJet M S hn i l) x := by
  have hp := shared_paid (k:=k) (j:=i) (t:=t) L (Rapid.device hn (Nat.le_add_right n n) l)
    (Twin.Proofs.WLMI.Rapid.device C.link hn (Nat.le_add_right n n) l)
    M (Layer.method S hn (Nat.le_add_right n n))
    (Twin.Proofs.WLMI.Layer.method C.link S hn (Nat.le_add_right n n)) x
  constructor
  · apply (trace (Twin.Proofs.WLMI.Flag.leadingJet C.link M S hn i l) x).mpr
    intro u
    exact (hp u (h u)).check
  · intro u
    exact (hp u (h u)).time

theorem dense_core (L : Laws C) (B : Pull C) (D : Ledger C k q w)
    (M : MM.Shapes) (S : MM.Square) (R : Flag.Policy) (hn : 0 < n)
    (i : ℕ) (hk : k ≤ b) (hi : i ≤ b) (hj : R.margin ≤ b) (hd : n+n ≤ 2^d)
    (ht : cost q w (sharedClock n (n+n) (normalization S n) t i) ≤ b)
    (h : ∀ x : Flag.Message K n l, O.dIn x →
      ∀ ξ, Shared C k t (Rapid.device hn (Nat.le_add_right n n) l) M
        (Layer.method S hn (Nat.le_add_right n n)) i
        (Flag.send i (x.2.1,x.2.2.1,x.2.2.2.2)) ξ) :
    SolvedDense C O b d (Flag.digits M S R hn i l) := by
  apply dense L B D M S R hn i hk hi hj hd
  intro x hx
  exact (leading_clock L M S hn i l _ (h x hx)).ready ht

end WLMI.ThreadBits.Digits
