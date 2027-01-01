import FastLDMI.TS2.Plant.Request
import FastLDMI.TS2.Transfer.Endgame
import FastLDMI.Pulse.Task
import FastLDMI.TS2.Gauge.Shield
import FastLDMI.TS2.Rates.Supply

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Stitch
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
open Numeric.Dispatch Scaling
open Recursive (Labels Space Answer PairTable)
set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {N a m h c E T n k l i b r u v f M H L C D : ℕ}
  {δ γ ε : ℝ} {p : Plant.Code} {s : Tied.Source K} {q : Rates.Factory}
  {A : PairTable m K} {w : Fin m → ℕ} {α : Labels m → K}
  {x : Recursive.Result m K} {y : Store (Space m) K}
  {P : Matrix (Space m) (Space m) K} {j : ℤ}

def axis (m : ℕ) : Axis (Space m) := Global.both (Global.rows m) m

/-- Tags for the three summands are serialized in consecutive intervals. -/
def serialize (m : ℕ) : Space m ≃ Fin (8*m+4) :=
  ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by unfold Numeric.Entry.Code.width Global.rows;omega))

theorem axis_eq (m : ℕ) : (axis m).len = 8*m+4 := Strip.axis _ (serialize m)

theorem room (p : 0 < m) : 16*m+8 ≤ 2^Rates.depth m := by
  have v : 5+bits m ≤ Rates.depth m := by unfold Rates.depth bits;have := limit_log m;omega
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) v)
  rw [pow_add]
  have := bits_cover m
  omega

theorem within (p : 0 < m) (t : m ≤ N) : Rates.depth m ≤ Rates.depth N := by
  have k := (bits_test p (bits N)).mpr
  have z : bits m ≤ bits N := le_of_not_gt (fun e => (bits_cover N).not_ge ((k e).trans t))
  exact Nat.mul_le_mul_left _ z

theorem toll_le (β : MM.Bank) (K : Type) [Field K] (p : 0 < m) (t : m ≤ N) :
    Transfer.toll β K (Rates.depth m) m ≤ Transfer.toll β K (Rates.depth N) m := by
  have h := within p t
  unfold Transfer.toll Flat.factor Flat.rate TF.prep DNS.budget DNS.rate TF.rate
  gcongr

theorem levels_time (p : 0 < m) : (Rates.Scalar.levels m).time ≤ 100*(m+1) := by
  have z := bits_le p
  obtain ⟨a,k⟩ := Rates.Scalar.count_spec (k:=0) (b:=m+m) p (Nat.zero_le _) (by omega)
  rw [pow_zero,Nat.sub_zero] at a k
  simp only [Rates.Scalar.levels,Pulse.bind_time,Pulse.bind_val,Pulse.plus,a,External.scale_le]
  omega

end
end FastLDMI.TS2.Stitch
