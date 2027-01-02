import NR15.Flag.LaneCollect

/-! The sum of the scheduled increments is the same update as
direct application of one normalized principal and its projection.
Only sign reversal is needed for retirement queries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lane
open NR53 NR15.Run Roster Finset
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t a b L : ℕ}


variable {z : Meta F} {d : Mem F} {v : F}

def delta (z : Meta F) (n t i : ℕ) (d : Mem F) (v : F) :=
  collect z n t i d v + slice z 1 1 t i d v

theorem add_delta (m : Mem F) (g : Current z i)
    (p : z.2.1 i ≠ 0 → rangeHit z i) (top : Nat.log 2 (count z+1) ≤ n) :
    m (z.1.1.1.1.2 i) + delta z n t i d v = Roster.update z.1 i m d - z.2.1 i*v := by
  rw [delta,total g top,by_pivot,Roster.update]
  split
  · ring
  next h => simp [not_ne_iff.mp (mt p h)]

theorem sub_delta (m : Mem F) (g : Current z i)
    (p : z.2.1 i ≠ 0 → rangeHit z i) (top : Nat.log 2 (count z+1) ≤ n) :
    Roster.update z.1 i m d - z.2.1 i*v - delta z n t i d v = m (z.1.1.1.1.2 i) := by
  rw [← add_delta m g p top,add_sub_cancel_right]

end NR15.Flag.Lane
