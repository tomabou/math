import NR15.Boot.Size
import NR15.Flag.ArbitrarySource
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Boot

open NR53 NR15.Digit NR15.Flag NR15.Tier.Study Finset
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F} {k n h j : ℕ} {σ δ : ℝ}

theorem spending (t : Stage F) : Station.allowance (1/2) t t.rows (big t) t.rows ≤
    (↑(Late.constant 3 * coeff):ℝ)*t.bill 7 7 := by
  have l : (↑(t.rows+2:ℕ):ℝ) ≤ ↑(3:ℕ)*(Late.major t.rows:ℝ)^(1:ℝ) := by
    rw [Real.rpow_one]
    have u := (wide t).rank
    have z := t.bounds.2.1
    unfold Late.major
    norm_cast
    omega
  rw [Nat.cast_mul,mul_assoc]
  exact (Late.bound (wide t) (by norm_num : (3/2:ℝ)+1/2+1 ≤ 3) l).trans
    (mul_le_mul_of_nonneg_left (guard t) (by positivity))

open NR53.Phys NR53.Phys.Uncut NR53.Substitute.Pool

def result (t : Stage F) :=
  Station.close (by norm_num : (0:ℝ) < 1/2) t (start t) t.rows

theorem paid_result : Paced F (fun t : Stage F => Station.source t (start t) t.rows)
    (fun t => Digit.bare (result t)) (fun t => t.bill 7 7) (fun t => t.limit 1) := by
  obtain ⟨j⟩ := issuer F
  have d : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨engine⟩ := Timeline.Track.Wide.numerical j d
  have h := Station.paid_close (T:=id) (X:=start) (H:=Stage.rows) (N:=big)
    (B:=Stage.rows) (E:=Stage.rows) engine d starts (fun _ => le_rfl)
  exact higher_reserve (h.grow (Late.constant 3 * coeff) spending) 1600004
    (fun t => (logFactor_mono (Nat.le_add_right ..)).trans (size_log t))


end NR15.Boot
