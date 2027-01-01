import FactorBounds

/-! # Heights for repeated rank improvements

A pass builds the shared arrays once, then calls the scalar solver at most
`N^2` times. Its answers are displacements of height at most `Y`. After `t`
successful passes the position is a sum of `t` such vectors, and all other
arrays are rebuilt from the original inputs.
-/

set_option autoImplicit false
namespace SymbolicRank

/-- Position after at most `t` successful passes. -/
def pointHt (t Y : ℕ) := 1 + t * (Y + 1)

namespace RankLoop

def valueHt (N L Y : ℕ) := hEval N (L + pointHt N Y)

def arraysHt (N L Y : ℕ) :=
  hFactor N L + valueHt N L Y + hElim N (valueHt N L Y)

end RankLoop

/-- Height supplied to the scalar solver. -/
def entryHt (N L Y : ℕ) := hEntry N (RankLoop.arraysHt N L Y)

/-- (H) is the peak height within one scalar search. -/
def hRank (N L Y H : ℕ) := H + entryHt N L Y + L + Y + 1

namespace RankLoop
variable (N L Y H : ℕ)

theorem point_next (t Y : ℕ) : pointHt t Y + Y + 1 = pointHt (t+1) Y := by
  unfold pointHt
  ring

theorem point_mono {t N : ℕ} (le : t ≤ N) : pointHt t Y ≤ pointHt N Y :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

theorem value_min : pointHt N Y ≤ valueHt N L Y := by
  unfold valueHt hEval
  ring_nf
  omega

theorem entry_min : arraysHt N L Y ≤ entryHt N L Y := by
  unfold entryHt hEntry
  ring_nf
  omega

theorem entry_le : entryHt N L Y ≤ hRank N L Y H := by
  unfold hRank
  omega

theorem solver_le : H ≤ hRank N L Y H := by
  unfold hRank
  omega

theorem arrays_le : arraysHt N L Y ≤ hRank N L Y H :=
  (entry_min N L Y).trans (entry_le N L Y H)

theorem value_le : valueHt N L Y ≤ hRank N L Y H := by
  apply le_trans _ (arrays_le N L Y H)
  unfold arraysHt
  omega

theorem point_le : pointHt N Y ≤ hRank N L Y H :=
  (value_min N L Y).trans (value_le N L Y H)

theorem factor_le : hFactor N L ≤ hRank N L Y H := by
  apply le_trans _ (arrays_le N L Y H)
  unfold arraysHt
  omega

theorem elim_le : hElim N (valueHt N L Y) ≤ hRank N L Y H := by
  apply le_trans _ (arrays_le N L Y H)
  unfold arraysHt
  omega

end RankLoop
end SymbolicRank
