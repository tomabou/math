import Rank2.OnlineFrame.Exchange

/-! Direct reads of sparse correction factors and inherited rows. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

open Forest.Space Forest.Frame.Padding Numbered
variable (s : Turn I J T) {y : Bank A I J} {z : Bank A (I ⊕ T) J}

@[macro_inline] def cutEC {p : Bank A I J} (e : ∀ i j, EC (p i j) c b)
    (h : 0 < c) (f : J → Bool) (i : I) (j : J) :
    EC (Turn.off f p i j) c b := by
  unfold Turn.off
  split
  · exact (EC.lit false h).mono le_rfl (by omega)
  exact e i j

@[macro_inline] def past (e : ∀ i j, EC (y i j) c b)
    (h : 0 < c) (i : s.Past) (j : J) : EC (s.oldData y i j) c b :=
  cutEC e h s.old i.val j

variable [DecidableEq I] [DecidableEq J] [DecidableEq T]

@[macro_inline] def rightData (e : ∀ i j, EC (z i j) c b)
    (h : 0 < c) (i : s.Steps) (j : J) : EC (s.rightData z i j) c b := by
  rcases i with d|t|d
  · exact (EC.lit (decide (d.val=j)) h).mono le_rfl (by omega)
  · exact cutEC e h s.now (.inr t) j
  exact cutEC e h s.now d.val.val j

@[macro_inline] def leftData (e : ∀ i j, EC (y i j) c b)
    (h : b+1 ≤ c) (i : s.Next) (j : s.Steps) : EC (s.leftData y i j) c 0 := by
  rcases j with d|t|d
  · simp only [Turn.leftData,← move_eq s]
    exact EC.sub (EC.lit false (by omega))
      (arrangeEC (move s) (past s e (by omega)) (by omega) i d.val) (by omega)
  · simp only [Turn.leftData,← move_eq s]
    exact EC.sub (EC.lit false (by omega))
      (arrangeEC (M:=fun k j => y k.val (s.q j)) (move s)
        (fun k j => e k.val (s.q j)) (by omega) i t) (by omega)
  exact EC.lit (decide (i = d.val)) (by omega)
end Rank2.OnlineFrame
