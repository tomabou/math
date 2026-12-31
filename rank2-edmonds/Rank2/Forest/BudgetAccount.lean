import Rank2.Forest.BudgetScore

/-! Evaluate the proposed successor account from the two actual
partitions and the movement masks. The tests for a block boundary
use only additions, truncated subtractions, and comparisons. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace Epoch.Meter
open BudgetCode Bfs.Device Internal Transfer Space

variable {m p d n r : ℕ} {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {s : Lane m p} {e : Departure s}

def usedWith (e : Departure s) (Z : Memory m p) (flags : Support m) : Code A Index :=
  .plus (.plus (scale (support e.flight.scope) 2)
    (scale (card e.flight.changes) 3)) (scale (descentFrom s.Y Z flags) 13)

def used (e : Departure s) (Z : Memory m p) : Code A Index := usedWith e Z Z.frozen

def accountWith (D : Swing e) (flags : Support m) : Code A Index :=
  .plus (.number s.spent) (usedWith e D.Z flags)

def account (D : Swing e) : Code A Index := accountWith D D.Z.frozen

def price (m : ℕ) := 3000*width m*levels m

theorem account_ok (g : Gauge K) (x : A K) (D : Swing e) :
    Meets ((account D).run (height g) x) D.spent (2000*width m*levels m) 0 := by
  have hh := plus (numeral g x s.spent)
    (plus (plus (scaled (support_ok g x e.flight.scope) 2)
      (scaled (card_ok g x e.flight.changes (size_nodes s.Y)) 3))
      (scaled (descent_ok g x s.Y D.Z) 13))
  refine hh.weaken ?_ le_rfl
  unfold levels width
  generalize Nat.log 2 (1+m) = k
  ring_nf
  omega

def permit (e : Departure s) (b : ℕ) : Code A Flag :=
  bothTrue (.le (.plus (.number s.spent) (scale (support e.flight.scope) 2)) (.number b))
    (.le (.plus (.number s.delay) (support e.flight.scope)) (.number b))

theorem permit_ok (g : Gauge K) (x : A K) (e : Departure s) (b : ℕ) :
    Meets ((permit e b).run (height g) x)
      (decide (s.spent+2*e.size ≤ b ∧ s.delay+e.size ≤ b)) (price m-1) 0 := by
  have hv := support_ok g x e.flight.scope
  have h := bothTrue_meets
    (BudgetCode.le (plus (numeral g x s.spent) (scaled hv 2)) (numeral g x b))
    (BudgetCode.le (plus (numeral g x s.delay) hv) (numeral g x b))
  have hh (a b : Prop) [Decidable a] [Decidable b] :
      decide (a ∧ b) = (decide a && decide b) :=
    Bool.eq_iff_iff.mpr (by simp)
  rw [hh]
  refine h.weaken ?_ le_rfl
  unfold price levels width
  generalize Nat.log 2 (1+m) = k
  ring_nf
  omega

theorem price_pos (m : ℕ) : 0 < price m := by unfold price width levels; positivity

end Epoch.Meter
end Rank2.Forest
