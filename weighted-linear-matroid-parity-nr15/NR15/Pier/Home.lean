import NR15.Pier.Slice
import NR15.Pier.Volume
import NR15.Ascent.Show
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pier

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
  {a₀ : Body F} {r p : ℕ} {J K : Selection p} {S T : Selection r}

open NR15.Root.High.Glide

theorem reach_cut (t : Digit.Stage F) (j : ℕ) :
    wide t*life t j ≤ 16*gate t j := by
  unfold life gate
  rw [mul_left_comm 16]
  exact Nat.mul_le_mul_left _ (min_le_left ..)

theorem stage (j : ℕ) (a : Digit.Stored t.array.matrix t.charge (t.read s) s)
    {χ : Fin (Digit.width s) → Bool} (f : Mouth.FitsRows χ (Digit.height s)) :
    Chain.Stage (scale t s j) χ (Digit.height s) (life t j) (wide t) (gate t j) 16 := by
  have b : Digit.height s ≤ 2*t.rows := a.rows
  have e : Digit.height s ≤ high t := by unfold Root.High.high;omega
  have w : Digit.width s ≤ wide t := by
    have i : Digit.width s ≤ 2*(t.pairs+t.rows) := a.span
    unfold Root.High.wide;omega
  have m : life t j ≤ high t := min_le_right _ _
  have l := threshold_pos t j
  have q := high_pos t
  refine ⟨⟨f,positive a,by unfold life;omega,w,m.trans (high_le t),?_,reach_cut t j,?_,rfl,
    e.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)),w⟩,
    m.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))⟩
  · rcases le_total (16*threshold t j) (high t) with x|x
    · rw [life,min_eq_left x]
      have z := h₀_lower t
      have r := Nat.mul_le_mul (show h₀ t ≤ threshold t j from Nat.le_add_right ..) (show h₀ t ≤ threshold t j from Nat.le_add_right ..)
      rw [sq] at z
      rw [mul_mul_mul_comm]
      omega
    rw [life,min_eq_right x]
    exact e.trans (Nat.le_mul_of_pos_right _ q)
  change wide t*threshold t j ≤ 2*wide t*threshold t j
  rw [mul_assoc]
  omega

end NR15.Pier
