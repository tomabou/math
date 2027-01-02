import NR15.Cut.Bases
import NR15.Cut.Volume
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
variable {x : Attempt F c}

open NR15.Root.High.Logbook NR15.Cut
open NR53.Repair.Actual.Forest
variable {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}


theorem wide_fee (t : Digit.Stage F) (j : ℕ) {q : ℕ} (b :
    q * (2*Root.High.wide t*threshold t j) ≤ (10*Root.High.wide t*t.rows)*life t j) :
    q ≤ Glide.batch t * Glide.batch t := by
  have e : q ≤ 80*t.rows := by
    let u := Root.High.wide t
    have y : 0 < u := (high_pos t).trans (high_le t)
    apply le_of_mul_le_mul_right _ (show 0 < 2*u*threshold t j from
      Nat.mul_pos (Nat.mul_pos (by decide) y) (threshold_pos t j))
    apply b.trans
    apply (Nat.mul_le_mul_left _ (show life t j ≤ 16*threshold t j from min_le_left ..)).trans
    exact le_of_eq (by dsimp only [u];ring)
  have h := (h₀_lower t).trans (Nat.pow_le_pow_left (small_h t) 2)
  rw [←sq,Glide.batch,mul_pow]
  omega

theorem Return.short (a : Return δ k x) (cap : Fin (wide₁ x) → ℕ) :
    Cut.Short (block x) (scale₁ x) a.board.2.1 a.q.z.hit cap := by
  have r := fun i => (Cut.measured a.later (scale₁ x) cap i).trans (a.depth_bound i)
  constructor
  · apply wide_fee (t₁ x) (turn₁ x)
    exact (Cut.volume (scale₁ x) cap r).trans (Nat.mul_le_mul_right _ (Pier.total_volume (saved x)))
  intro i
  exact (r i).trans (by have := (room x).tall; omega)


end NR15.Bay
